"""Independent unrooted enumeration and exact finite score calculations."""

from collections import Counter
from itertools import product
from math import comb


def unrooted_trees(n):
    """Insert each next leaf on an edge, invertible by deleting that leaf."""
    trees = [((-1, 0), (-1, 1), (-1, 2))]
    for leaf in range(3, n):
        vertex = 1-leaf
        trees = [edges[:j]+edges[j+1:]+((a, vertex), (b, vertex), (vertex, leaf))
                 for edges in trees for j, (a, b) in enumerate(edges)]
    return trees


def split_masks(edges, n):
    adjacency = {vertex: set() for edge in edges for vertex in edge}
    for a, b in edges:
        adjacency[a].add(b)
        adjacency[b].add(a)
    masks = set()
    for a, b in edges:
        if a >= 0 or b >= 0:
            continue
        visited = {b}
        stack = [a]
        mask = 0
        while stack:
            vertex = stack.pop()
            if vertex in visited:
                continue
            visited.add(vertex)
            stack.extend(adjacency[vertex])
            if vertex >= 0:
                mask |= 1 << vertex
        if mask & (1 << (n-1)):
            mask ^= (1 << n)-1
        masks.add(mask)
    return frozenset(masks)


def score_all_assignments(edges, n, character):
    leaves = {i: (character >> i)&1 for i in range(n)}
    internal = sorted({v for edge in edges for v in edge if v < 0})
    return min(sum(states[a] != states[b] for a, b in edges)
               for states in (leaves | dict(zip(internal, bits))
                              for bits in product((0, 1), repeat=len(internal))))


def polynomial_profiles(n, truth, expected_normalizer):
    trees = {split_masks(graph, n): graph for graph in unrooted_trees(n)}
    assert len(trees) == len(unrooted_trees(n))
    normalizer = Counter(len(source & truth) for source in trees)
    assert tuple(normalizer[i] for i in range(n-2)) == expected_normalizer
    masks = set().union(*trees)
    cost = {tree: {c: score_all_assignments(graph, n, c) for c in masks}
            for tree, graph in trees.items()}
    baseline = {source: sum(cost[truth][c] for c in source) for source in trees}
    means, seconds = {}, {}
    for candidate in trees:
        if candidate == truth:
            continue
        means[candidate] = [0]*(n-2)
        seconds[candidate] = [0]*(n-2)
        for source in trees:
            contrast = sum(cost[candidate][c] for c in source)-baseline[source]
            degree = len(source & truth)
            means[candidate][degree] += contrast
            seconds[candidate][degree] += contrast*contrast
    return means, seconds, sum(baseline.values())


def shift(coefficients):
    return [sum(comb(j, i)*coefficients[j] for j in range(i, len(coefficients)))
            for i in range(len(coefficients))]


def check_coefficients():
    for n, truth, expected_normalizer in (
        (4, frozenset({5}), (2, 1)),
        (5, frozenset({9, 13}), (10, 4, 1)),
        (6, frozenset({12, 17, 29}), (68, 30, 6, 1)),
    ):
        means, _, total = polynomial_profiles(n, truth, expected_normalizer)
        assert all(min(shift(values)) >= 0 and shift(values)[1] > 0 for values in means.values())
        if n == 6:
            assert total == 621
    truth = frozenset({17, 25, 29})
    competing = frozenset({12, 17, 29})
    expected = [-10, 0, 3, 1]
    means, seconds, total = polynomial_profiles(6, truth, (74, 24, 6, 1))
    assert total == 627 and means.pop(competing) == expected
    assert seconds[competing] == [10, 8, 5, 1]
    for values in means.values():
        shifted_gap = shift([a-b for a, b in zip(values, expected)])
        assert min(shifted_gap) >= 0 and sum(shifted_gap) > 0


if __name__ == "__main__":
    check_coefficients()
    print("Independent unrooted graphs and internal-state scores reproduce the moment coefficients")
