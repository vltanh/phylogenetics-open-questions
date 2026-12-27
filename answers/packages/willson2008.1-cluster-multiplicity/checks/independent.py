"""Compare recognition with exhaustive small-network and Boolean-history oracles."""

from collections import defaultdict
from itertools import combinations, permutations, product

from verify import recognize


def closure(size, edges):
    reaches = [[a == b or (a, b) in edges for b in range(size)] for a in range(size)]
    for middle in range(size):
        for a in range(size):
            if reaches[a][middle]:
                for b in range(size):
                    reaches[a][b] |= reaches[middle][b]
    return reaches


def network_geometry(size, edges):
    reaches = closure(size, edges)
    if not all(reaches[0]):
        return None
    if any(reaches[a][c] and reaches[c][b] for a, b in edges
           for c in range(size) if c not in (a, b)):
        return None
    parents = [{a for a, b in edges if b == v} for v in range(size)]
    required = {0} | {v for v in range(size) if sum(a == v for a, _ in edges) <= 1}
    normal = closure(size, {(a, b) for a, b in edges if len(parents[b]) == 1})
    return reaches, parents, required, normal


def is_base(sampled, required, normal):
    return required <= sampled and all(any(row[x] for x in sampled) for row in normal)


def legal(parents, origin, states):
    if states[0]:
        return False
    for v, ps in enumerate(parents[1:], start=1):
        if v == origin:
            if not states[v]:
                return False
        elif ((states[v] and not any(states[p] for p in ps))
              or (len(ps) == 1 and states[v] != states[next(iter(ps))])
              or (origin in ps and not states[v])):
            return False
    return True


def histories(parents, labels):
    size = len(parents)
    result = defaultdict(set)
    for origin in range(1, size):
        for tail in product((0, 1), repeat=size - 1):
            states = (0,) + tail
            if legal(parents, origin, states):
                support = frozenset(x for x, v in labels.items() if states[v])
                assert support
                result[support].add((origin, states))
    assert all(len(fits) == 1 for fits in result.values())
    return result


def compare(root, other_samples, max_size):
    model_patterns = defaultdict(set)
    for size in range(len(other_samples) + 1, max_size + 1):
        possible_edges = list(combinations(range(size), 2))
        for count in range(size - 1, len(possible_edges) + 1):
            for edge_list in combinations(possible_edges, count):
                geometry = network_geometry(size, set(edge_list))
                if geometry is None:
                    continue
                reaches, parents, required, normal = geometry
                for sampled in combinations(range(1, size), len(other_samples)):
                    if not is_base({0, *sampled}, required, normal):
                        continue
                    for order in permutations(sampled):
                        labels = dict(zip(other_samples, order)) | {root: 0}
                        clusters = [frozenset(x for x, i in labels.items() if reaches[v][i])
                                    for v in range(1, size)]
                        supports = histories(parents, labels)
                        for v, c in enumerate(clusters, start=1):
                            [(origin, _)] = supports[c]
                            assert origin == v
                        model_patterns[frozenset(clusters)].add(frozenset(supports))
    patterns = tuple(frozenset(c) for k in range(1, len(other_samples) + 1)
                     for c in combinations(other_samples, k))
    samples = {root, *other_samples}
    for bound in range(3):
        for counts in product(range(4), repeat=len(patterns)):
            strong = frozenset(s for s, n in zip(patterns, counts) if n > bound)
            if len(strong) >= max_size:
                continue
            panel = [s for s, n in zip(patterns, counts) for _ in range(n)]
            observed = set(panel)
            oracle = any(observed <= patterns for patterns in model_patterns.get(strong, ()))
            assert (recognize(panel, samples, root, bound) is not None) == oracle, (bound, counts)


def check_sharpness():
    shared = {(0, 1), (1, 2), (1, 3), (3, 4), (3, 5)}
    labels = {'r': 0, 's': 2, 'h': 4, 'y': 5}
    for hybrid, other in ((4, 'y'), (5, 'h')):
        edges = shared | {(2, hybrid)}
        _, parents, required, normal = network_geometry(6, edges)
        assert is_base(set(labels.values()), required, normal)
        matches = histories(parents, labels)
        [(origin, states)] = matches[frozenset(('s', other))]
        assert origin == 1 and not states[hybrid] and states[2] and states[3]


if __name__ == "__main__":
    # The root and threshold supports prescribe the number of vertices.
    # With three samples the pair-MRCA bound fits within this search.
    compare('r', ('a', 'b'), 6)
    compare('r', ('a', 'b', 'c'), 6)
    assert recognize([set()], {'r'}, 'r', 0) is not None
    assert recognize([set()], {'r'}, 'r', -1) is None
    check_sharpness()
    print("Finite recognition oracle and both strict-threshold examples agree.")
