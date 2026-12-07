"""Exact-arithmetic topology-only partial stepwise addition."""
from fractions import Fraction
from math import comb, lcm, prod


def edge(a, b):
    return (a, b) if a < b else (b, a)


def adjacency(tree):
    graph = {}
    for a, b in tree:
        graph.setdefault(a, []).append(b)
        graph.setdefault(b, []).append(a)
    return graph


def labels(tree):
    return sorted(node for node in adjacency(tree) if node >= 0)


def canonical(tree):
    """Root at the smallest leaf and number internal nodes in preorder."""
    graph = adjacency(tree)
    root = min(node for node in graph if node >= 0)
    neighbor = graph[root][0]

    def rooted_code(node, parent):
        if node >= 0:
            return node, node
        descendants = sorted(
            (rooted_code(other, node) for other in graph[node] if other != parent),
            key=lambda item: item[0],
        )
        return descendants[0][0], (node, descendants[0][1], descendants[1][1])

    _, rooted = rooted_code(neighbor, root)
    mapping = {node: node for node in graph if node >= 0}
    next_internal = -1

    def number(code):
        nonlocal next_internal
        if isinstance(code, tuple):
            node, left, right = code
            mapping[node] = next_internal
            next_internal -= 1
            number(left)
            number(right)

    number(rooted)
    result = tuple(sorted(edge(mapping[a], mapping[b]) for a, b in tree))
    return result, mapping


def triple(leaves):
    return tuple((-1, leaf) for leaf in sorted(leaves))


def insert(tree, branch, leaf):
    internal = min(a for a, _ in tree) - 1
    edges = set(tree)
    edges.remove(branch)
    a, b = branch
    edges.update(edge(internal, node) for node in (a, b, leaf))
    return canonical(edges)[0]


def delete(tree, leaf):
    graph = adjacency(tree)
    parent, = graph[leaf]
    a, b = (other for other in graph[parent] if other != leaf)
    reduced = {branch for branch in tree if parent not in branch}
    reduced.add(edge(a, b))
    smaller, mapping = canonical(reduced)
    return smaller, edge(mapping[a], mapping[b])


def restrict(tree, leaves):
    for leaf in sorted(set(labels(tree)) - set(leaves), reverse=True):
        tree, _ = delete(tree, leaf)
    return tree


def histories(tree, order):
    """Yield (prefix, leaf, insertion edge) in reverse chronological order."""
    for leaf in reversed(order):
        tree, branch = delete(tree, leaf)
        yield tree, leaf, branch


def weighted_choice(items, weights, rng):
    weights = [Fraction(value) for value in weights]
    denominator = lcm(*(value.denominator for value in weights))
    counts = [int(value * denominator) for value in weights]
    ticket = rng.randrange(sum(counts))
    for item, count in zip(items, counts, strict=True):
        if ticket < count:
            return item
        ticket -= count
    raise AssertionError("unreachable ticket")


def choices(prefix, leaf, guide):
    children = [insert(prefix, branch, leaf) for branch in prefix]
    scores = [Fraction(guide(tree)) for tree in children]
    if min(scores) <= 0:
        raise ValueError("insertion guide scores must be positive")
    return children, scores


def grow(prefix, order, guide, rng):
    for leaf in order:
        children, scores = choices(prefix, leaf, guide)
        prefix = weighted_choice(children, scores, rng)
    return prefix


def grow_uniform(prefix, order, rng):
    for leaf in order:
        prefix = insert(prefix, rng.choice(prefix), leaf)
    return prefix


def growth_probability(tree, order, guide):
    result = Fraction(1)
    for prefix, leaf, branch in histories(tree, order):
        _, scores = choices(prefix, leaf, guide)
        result *= scores[prefix.index(branch)] / sum(scores)
    return result


def uniform_weight(_tree):
    return 1


def pluck(tree, count, score, rng):
    leaves = labels(tree)
    removed = []
    for _ in range(count):
        scores = [Fraction(score(tree, leaf)) for leaf in leaves]
        if min(scores) <= 0:
            raise ValueError("plucking scores must be positive")
        chosen = weighted_choice(leaves, scores, rng)
        leaves.remove(chosen)
        removed.append(chosen)
    return tuple(removed)


def plucking_probability(tree, removed, score):
    remaining = {leaf: Fraction(score(tree, leaf)) for leaf in labels(tree)}
    total = sum(remaining.values())
    probability = Fraction(1)
    for leaf in removed:
        mass = remaining.pop(leaf)
        probability *= mass / total
        total -= mass
    return probability


def acceptance(old, new, target, forward, reverse):
    return min(Fraction(1), Fraction(target(new)) * reverse /
               (Fraction(target(old)) * forward))


def accepted(old, new, target, forward, reverse, rng):
    alpha = acceptance(old, new, target, forward, reverse)
    return new if weighted_choice((True, False), (alpha, 1 - alpha), rng) else old


def local_step(tree, removal_rate, score, guide, target, rng):
    """Use the binomial removal count truncated to retain at least three leaves."""
    n = len(labels(tree))
    counts = range(n - 2)
    p = Fraction(removal_rate)
    if not 0 <= p < 1:
        raise ValueError("removal_rate must lie in [0, 1)")
    masses = [comb(n, r) * p**r * (1 - p)**(n - r) for r in counts]
    removed = pluck(tree, weighted_choice(counts, masses, rng), score, rng)
    order = list(removed)
    rng.shuffle(order)
    backbone = restrict(tree, set(labels(tree)) - set(removed))
    candidate = grow(backbone, order, guide, rng)
    if candidate == tree:
        return tree
    forward = plucking_probability(tree, removed, score) * growth_probability(candidate, order, guide)
    reverse = plucking_probability(candidate, removed, score) * growth_probability(tree, order, guide)
    return accepted(tree, candidate, target, forward, reverse, rng)


def global_proposal_probability(tree, order, guide, uniform_fraction):
    delta = Fraction(uniform_fraction)
    count = prod(2 * k - 3 for k in range(3, len(order) + 3))
    if delta == 1:
        return delta / count
    return (1 - delta) * growth_probability(tree, order, guide) + delta / count


def step(tree, removal_rate, score, guide, target, global_fraction, uniform_fraction, rng):
    """Mix local PSA and a fixed-triple independence proposal."""
    gamma = Fraction(global_fraction)
    if weighted_choice((False, True), (1 - gamma, gamma), rng) is False:
        return local_step(tree, removal_rate, score, guide, target, rng)
    leaves = labels(tree)
    backbone, order = triple(leaves[:3]), leaves[3:]
    delta = Fraction(uniform_fraction)
    uniform = weighted_choice((True, False), (delta, 1 - delta), rng)
    candidate = grow_uniform(backbone, order, rng) if uniform else grow(backbone, order, guide, rng)
    if candidate == tree:
        return tree
    forward = global_proposal_probability(candidate, order, guide, delta)
    reverse = global_proposal_probability(tree, order, guide, delta)
    return accepted(tree, candidate, target, forward, reverse, rng)
