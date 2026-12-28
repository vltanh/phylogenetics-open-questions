"""Exact conditional decisions for small undirected graphs."""

from fractions import Fraction as Q
from functools import cache
from itertools import combinations
from math import comb


def score(n, edges):
    # An integer cut meets the decimal threshold iff 10**cut <= n.
    values = [Q(2)]
    for size in range(1, n // 2 + 1):
        for labels in combinations(range(n), size):
            side = set(labels)
            cost = sum((u in side) != (v in side) for u, v in edges)
            if 10**cost <= n:
                values.append(Q(cost, size * (n - size)))
    return min(values)


def decision(observed, rank, level=Q(1, 20)):
    if rank > level or observed > 1:
        return 'retain'
    return 'CC' if observed == 0 else 'WCC'


@cache
def connected(n, edges):
    """Count labeled connected graphs by the component of vertex zero."""
    if edges < n - 1 or edges > comb(n, 2):
        return 0
    total = comb(comb(n, 2), edges)
    for size in range(1, n):
        for inside in range(size - 1, min(edges, comb(size, 2)) + 1):
            total -= (comb(n - 1, size - 1) * connected(size, inside)
                      * comb(comb(n - size, 2), edges - inside))
    return total


def disconnected_rank(n, edges):
    total = comb(comb(n, 2), edges)
    return 1 - Q(connected(n, edges), total)


def rank_check(n):
    # Enumerate each fixed-count null stratum, recomputing the search on every graph.
    universe = list(combinations(range(n), 2))
    for count in range(len(universe) + 1):
        scores = [score(n, g) for g in combinations(universe, count)]
        assert Q(scores.count(0), len(scores)) == disconnected_rank(n, count)
        ranks = {s: Q(sum(t <= s for t in scores), len(scores)) for s in set(scores)}
        for level in {Q(0), Q(1, 20), *ranks.values()}:
            splits = sum(decision(s, ranks[s], level) != 'retain' for s in scores)
            assert Q(splits, len(scores)) <= level


def illustrative_decisions():
    # A path is connected and attains the minimum positive score.
    path = [(i, i + 1) for i in range(9)]
    assert score(10, path) == Q(1, 25)
    # A balanced bridge in a tree determines the split and the tree on each side.
    trees = comb(10, 5) // 2 * 25 * connected(5, 4)**2
    null = disconnected_rank(10, 9) + Q(trees, comb(45, 9))
    assert null == Q(12852029, 13633279)
    assert decision(score(10, path), null) == 'retain'
    print('Path, retain, rank', null)

    isolated = list(combinations(range(9), 2))
    assert score(10, isolated) == 0
    null = disconnected_rank(10, len(isolated))
    assert null == Q(10, comb(45, 9))
    assert decision(score(10, isolated), null) == 'CC'
    print('Isolated vertex, CC, rank', null)

    linked = list(combinations(range(5), 2)) + list(combinations(range(5, 10), 2)) + [(4, 5)]
    assert score(10, linked) == Q(1, 25)
    # A connected graph with this score must have a balanced bridge.
    # With 21 edges all remaining pairs inside each side must be present.
    bridges = comb(10, 5) // 2 * 25
    null = disconnected_rank(10, 21) + Q(bridges, comb(45, 21))
    assert decision(score(10, linked), null) == 'WCC'
    print('Linked cliques, WCC, rank', null, float(null))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    rank_check(5)
    rank_check(6)
    illustrative_decisions()
