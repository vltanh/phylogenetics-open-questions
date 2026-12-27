"""Deterministic tier-preserving rNNI* routing and stackless enumeration.

A family is a sorted tuple of cluster bit masks. A chain is a tuple of
families in decreasing width. The reference implementation takes valid
chains on singleton families or valid suffixes as input.
"""

from functools import lru_cache
from itertools import combinations

TREE = 0
RETICULATION = 1


def singletons(size):
    return tuple(1 << i for i in range(size))


def successors(family):
    clusters = set(family)
    moves = {}
    for a, b in combinations(family, 2):
        endpoint = tuple(sorted(clusters - {a, b} | {a | b}))
        moves[endpoint] = TREE
    for triple in combinations(family, 3):
        for b in triple:
            a, c = (arm for arm in triple if arm != b)
            endpoint = tuple(sorted(clusters - set(triple) | {a | b, b | c}))
            moves[endpoint] = RETICULATION
    return moves


def feasible(width, remaining):
    return 0 <= remaining <= max(0, width - 2)


def some_completion(start, remaining):
    if not feasible(len(start), remaining):
        raise ValueError("infeasible reticulation count")
    chain = [start]
    while len(chain[-1]) > 1:
        kind = RETICULATION if remaining else TREE
        options = successors(chain[-1])
        chain.append(min(end for end, event in options.items() if event == kind))
        remaining -= kind
    return tuple(chain)


def reticulations(chain):
    return sum(successors(a)[b] for a, b in zip(chain, chain[1:]))


def family(order):
    return tuple(sorted(order))


def spine(order, count):
    """Create the chain with the first pair of arms and the next count pivots."""
    if not feasible(len(order), count) or not order:
        raise ValueError("invalid spine")
    out = [family(order)]
    while len(order) > 1:
        a, b = order[:2]
        if count:
            c = order[2]
            order = (a | c, b | c) + order[3:]
            count -= 1
        else:
            order = (a | b,) + order[2:]
        out.append(family(order))
    return tuple(out)


def sweep(order, k):
    """Exchange the first arm with the first pivot."""
    a, b, c = order[:3]
    yield spine(order, k)
    if k > 1:
        d = order[3]
        for suffix in sweep((a | d, b | d, c) + order[4:], k - 1):
            yield (family(order),) + suffix
    yield spine((c, b, a) + order[3:], k)


def exchange(order, k, i):
    """Return the swapped order and a path including both endpoint chains."""
    new = order[:i] + (order[i + 1], order[i]) + order[i + 2:]
    if not i:
        return new, [spine(order, k)]
    if i == 1 and k:
        return new, list(sweep((order[1], order[0]) + order[2:], k))
    if k and i == k + 1:
        a, b, c = order[:3]
        if k > 1:
            suffix = (a | c, b | c) + order[3:]
            _, path = exchange(suffix, k - 1, i - 1)
            return new, [(family(order),) + chain for chain in path]
        d = order[3]
        t = order[4:]
        return new, [
            spine(order, 1),
            spine((c, b, a, d) + t, 1),
            (family(order),) + spine((c | a, d, b | a) + t, 0),
            (family(order),) + spine((d | a, c, b | a) + t, 0),
            spine((d, b, a, c) + t, 1),
            spine(new, 1),
        ]
    return new, [spine(order, k), spine(new, k)]


def slide(order, k):
    """Push the initial merge of a and d past the reticulations and arm merge."""
    a, b = order[:2]
    d = order[k + 2]
    suffix = (a | d, b) + order[2:k + 2] + order[k + 3:]
    yield (family(order),) + spine(suffix, k)
    if k:
        c = order[2]
        for chain in slide((a | c, b | c) + order[3:], k - 1):
            yield (family(order),) + chain
    else:
        yield spine(order, 0)


def bridge(order, k, arms, pivot=None):
    """Construct a path from the spine into a prescribed first-event fiber."""
    path = [spine(order, k)]

    def swap(i):
        nonlocal order
        order, segment = exchange(order, k, i)
        assert path[-1] == segment[0]
        path.extend(segment[1:])

    for target, item in enumerate(arms + (() if pivot is None else (pivot,))):
        for i in range(order.index(item) - 1, target - 1, -1):
            swap(i)
    a, b = arms
    if pivot is not None:
        suffix = (a | pivot, b | pivot) + order[3:]
    elif not k:
        suffix = (a | b,) + order[2:]
    else:
        suffix = (a | b,) + order[2:]
        for i in range(1, k + 2):
            swap(i)
        segment = list(slide(order, k))
        assert path[-1] == segment[-1]
        path.extend(reversed(segment[:-1]))
    assert path[-1] == (family(order),) + spine(suffix, k - int(pivot is not None))
    assert len(path) - 1 <= 22 * len(order)
    return suffix, path


def first_events(order, k):
    if feasible(len(order) - 1, k):
        for pair in combinations(order, 2):
            yield pair, None
    if k:
        for triple in combinations(order, 3):
            for pivot in triple:
                yield tuple(a for a in triple if a != pivot), pivot


@lru_cache(maxsize=12)
def guide(order, k):
    """On overlapping bridges, prefer the shortest recorded prefix to the spine."""
    exits = {}
    parent = {}
    for arms, pivot in first_events(order, k):
        suffix, path = bridge(order, k, arms, pivot)
        exits[family(suffix)] = (suffix, k - int(pivot is not None))
        for i, chain in enumerate(path[1:], 1):
            candidate = (i, path[i - 1])
            if chain not in parent or candidate < parent[chain]:
                parent[chain] = candidate
    root = spine(order, k)
    parent[root] = (0, None)
    return exits, parent


def toward_spine(chain, order, k):
    exits, parent = guide(order, k)
    if chain in parent:
        return parent[chain][1]
    suffix, residual = exits[chain[1]]
    following = toward_spine(chain[1:], suffix, residual)
    assert following is not None
    return (chain[0],) + following


def normalization(chain, k):
    order = chain[0]
    path = [chain]
    while (chain := toward_spine(chain, order, k)) is not None:
        path.append(chain)
        assert len(path) - 1 <= 11 * len(order) * (len(order) + 1)
    return path


@lru_cache(maxsize=2)
def reversed_edges(target, count):
    path = normalization(target, count)
    return dict(zip(path[1:], path))


def next_move(chain, target, count):
    """Reroot at the target by reversing its path to the common spine."""
    if chain == target:
        return None
    edges = reversed_edges(target, count)
    if chain in edges:
        return edges[chain]
    return toward_spine(chain, chain[0], count)


def monotone_path(source, target):
    """Raise or lower the tier one unit at a time between the normalizations."""
    if source[0] != target[0]:
        raise ValueError("different initial families")
    k, j = reticulations(source), reticulations(target)
    yield from normalization(source, k)
    if k != j:
        sign = 1 if k < j else -1
        for i in range(k + sign, j + sign, sign):
            yield spine(source[0], i)
    yield from reversed(normalization(target, j)[:-1])


def neighbors(chain):
    """Generate all tier-preserving rNNI* neighbors."""
    for rank in range(1, len(chain) - 1):
        previous, current, following = chain[rank - 1:rank + 2]
        options = successors(previous)
        count = options[current] + successors(current)[following]
        for replacement, event in options.items():
            if replacement == current:
                continue
            next_event = successors(replacement).get(following)
            if next_event is not None and event + next_event == count:
                yield chain[:rank] + (replacement,) + chain[rank + 1:]


def reverse_walk(target, count):
    """Yield ('move', chain) on traversal and ('output', chain) on emission."""
    current = target
    even_depth = True
    yield "output", target
    after = None
    while True:
        child = next((candidate for candidate in sorted(neighbors(current))
                      if (after is None or candidate > after)
                      and next_move(candidate, target, count) == current), None)
        if child is not None:
            current = child
            after = None
            even_depth = not even_depth
            yield "move", current
            if even_depth:
                yield "output", current
            continue

        if current == target:
            return
        if not even_depth:
            yield "output", current
        after = current
        current = next_move(current, target, count)
        even_depth = not even_depth
        yield "move", current
