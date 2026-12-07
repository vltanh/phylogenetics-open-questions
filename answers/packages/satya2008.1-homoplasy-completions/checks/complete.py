"""Exact parsimony on incomplete binary haplotypes and unphased diploid dosages."""

from collections import Counter
from itertools import combinations, product


HAPLOID = {"0": ((0,),), "1": ((1,),), "?": ((0,), (1,))}
DIPLOID = {"0": ((0, 0),), "1": ((0, 1), (1, 0)), "2": ((1, 1),),
           "?": ((0, 0), (0, 1), (1, 0), (1, 1))}


def bit(word, k):
    return word >> k & 1


def subset(word, positions):
    return sum(bit(word, k) << i for i, k in enumerate(positions))


def components(adjacency):
    result = []
    unseen = set(range(len(adjacency)))
    while unseen:
        root = min(unseen)
        unseen.remove(root)
        todo = [root]
        for u in todo:
            for v in adjacency[u]:
                if v in unseen:
                    unseen.remove(v)
                    todo.append(v)
        result.append(sorted(todo))
    return result


def row_masks(left, right, choices):
    """Two-column gamete sets allowed by one observation, with phase respected."""
    masks = set()
    for first, second in product(choices[left], choices[right]):
        codes = {2*a + b for a, b in zip(first, second)}
        masks.add(sum(1 << value for value in codes))
    return masks


def conflict_components(rows, choices):
    """An edge means there exists a completion with all four gametes."""
    width = len(rows[0])
    packed_columns = list(zip(*rows))
    masks = {(a, b): row_masks(a, b, choices) for a, b in product(choices, repeat=2)}
    adjacency = [set() for _ in range(width)]
    for i, j in combinations(range(width), 2):
        counts = Counter(zip(packed_columns[i], packed_columns[j]))
        reachable = {0}
        for item, count in counts.items():
            # A four-gamete certificate uses at most four contributing rows.
            for _ in range(min(4, count)):
                reachable = {a | b for a, b in product(reachable, masks[item])}
                if 15 in reachable:
                    break
            if 15 in reachable:
                adjacency[i].add(j)
                adjacency[j].add(i)
                break
    return components(adjacency)


def valid_tuples(row, choices):
    return frozenset(tuple(sum(value << k for k, value in enumerate(copy))
                           for copy in zip(*columns))
                     for columns in product(*(choices[c] for c in row)))


def neighbors(width, available):
    return {u: tuple(v for k in range(width) if (v := u ^ (1 << k)) in available)
            for u in available}


def next_sets(layer, graph):
    return {seen | {v} for seen in layer for u in seen for v in graph[u] if v not in seen}


def local_completion(rows, choices, require_mutation):
    """Minimum connected cube vertex set and a consistent tuple for every row."""
    width = len(rows[0])
    domains = {row: valid_tuples(row, choices) for row in set(rows)}
    # An optimal set contains all members of one tuple for the first observation.
    seeds = {values[0] for values in min(domains.values(), key=len)}
    graph = neighbors(width, range(1 << width))
    layer = {frozenset({u}) for u in seeds}
    while layer:
        for seen in layer:
            if require_mutation and any(len({bit(v, k) for v in seen}) < 2 for k in range(width)):
                continue
            if all(any(all(v in seen for v in values) for values in domain)
                   for domain in domains.values()):
                chosen = {row: min(values for values in domain if all(v in seen for v in values))
                          for row, domain in domains.items()}
                return len(seen) - 1, [chosen[row] for row in rows]
        layer = next_sets(layer, graph)
    raise ValueError("No completion satisfies the observations")


def mst(seen, graph, weights):
    """Weighted spanning tree of a connected vertex set."""
    groups = {u: u for u in seen}

    def root(u):
        while groups[u] != u:
            u = groups[u]
        return u

    chosen = []
    edges = ((weights[(u ^ v).bit_length()-1], u, v)
             for u in seen for v in graph[u] if v in seen and u < v)
    for w, u, v in sorted(edges):
        a, b = root(u), root(v)
        if a != b:
            groups[a] = b
            chosen.append((u, v, w))
    return chosen


def weighted_steiner(terminal, weights):
    """Exact Steiner tree within the Buneman graph of a complete projection."""
    width = len(weights)
    pair_states = {(i, j): {(bit(x, i), bit(x, j)) for x in terminal}
                   for i, j in combinations(range(width), 2)}
    available = {x for x in range(1 << width)
                 if all((bit(x, i), bit(x, j)) in states
                        for (i, j), states in pair_states.items())}
    graph = neighbors(width, available)
    layer = {frozenset({min(terminal)})}
    best = mst(available, graph, weights)
    assert len(best) == len(available)-1
    bound = sum(w for _, _, w in best)
    while layer and len(next(iter(layer))) - 1 < bound:
        for seen in layer:
            if terminal <= seen:
                candidate = mst(seen, graph, weights)
                cost = sum(w for _, _, w in candidate)
                if cost < bound:
                    best, bound = candidate, cost
        layer = next_sets(layer, graph)
    return best


def normalize_splits(words, width):
    """Merge identical splits, orient them through the first word, and weight them."""
    reference = words[0]
    keys = {}
    original = []
    weights = []
    for k in range(width):
        column = tuple(bit(x ^ reference, k) for x in words)
        if not any(column):
            original.append(None)
            continue
        if column not in keys:
            keys[column] = len(weights)
            weights.append(0)
        index = keys[column]
        original.append(index)
        weights[index] += 1
    compressed = [sum(value << i for i, value in enumerate(row)) for row in zip(*keys)]
    return set(compressed), weights, original, reference


def assemble(words, width):
    """Lift exact complete-component Steiner trees and return ordinary full words."""
    terminal, weights, original, reference = normalize_splits(words, width)
    if not weights:
        return []
    ranks = range(len(weights))
    pairs = {(i, j): {(bit(x, i), bit(x, j)) for x in terminal}
             for i in ranks for j in ranks if i != j}
    adjacency = [{j for j in ranks if j != i and len(pairs[i, j]) == 4} for i in ranks]

    def expand(x):
        return reference ^ sum(bit(x, i) << k for k, i in enumerate(original)
                               if i is not None)

    union = []
    for positions in components(adjacency):
        a = positions[0]
        outside = set(ranks) - set(positions)
        assignments = {j: next(v for v in (0, 1) if {(0, v), (1, v)} <= pairs[a, j])
                       for j in outside}
        anchor = sum(v << j for j, v in assignments.items())
        restricted = {subset(x, positions) for x in terminal}

        def lift(x):
            return anchor | sum(bit(x, i) << k for i, k in enumerate(positions))

        for u, v, w in weighted_steiner(restricted, [weights[i] for i in positions]):
            union.append((expand(lift(u)), expand(lift(v)), w))
    # A traversal also discards any redundant edges before producing the witness.
    graph = {}
    for a, b, w in union:
        graph.setdefault(a, []).append((b, w))
        graph.setdefault(b, []).append((a, w))
    seen = {words[0]}
    queue = [words[0]]
    tree = []
    for a in queue:
        for b, w in graph.get(a, ()):
            if b not in seen:
                seen.add(b)
                queue.append(b)
                tree.append((a, b, w))
    assert set(words) <= seen
    return tree


def optimize(rows, diploid=False, return_tree=True, require_mutation=False):
    """Minimize substitutions over compatible completions and unrooted trees."""
    choices = DIPLOID if diploid else HAPLOID
    if not rows or not rows[0] or any(len(row) != len(rows[0]) or set(row) - choices.keys()
                                     for row in rows):
        raise ValueError("Expected a nonempty rectangular partial observation matrix")
    width = len(rows[0])
    n_copies = 2 if diploid else 1
    groups = conflict_components(rows, choices)
    completion = [[0] * n_copies for _ in rows]
    score = 0
    for positions in groups:
        observations = ["".join(row[k] for k in positions) for row in rows]
        local_score, local_copy = local_completion(observations, choices, require_mutation)
        score += local_score
        for i, values in enumerate(local_copy):
            for copy, word in enumerate(values):
                completion[i][copy] |= sum(bit(word, j) << k for j, k in enumerate(positions))
    tree = None
    if return_tree:
        words = [copy for row in completion for copy in row]
        tree = assemble(words, width)
        if require_mutation:
            u = words[0]
            for k in range(width):
                if all(bit(x, k) == bit(words[0], k) for x in words):
                    v = u ^ (1 << k)
                    tree.append((u, v, 1))
                    u = v
        assert score == sum(w for _, _, w in tree)
    return score, completion, tree, groups
