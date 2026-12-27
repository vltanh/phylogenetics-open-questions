"""Exact enumeration under the cut representation of a quartet with true split 01|23."""

from fractions import Fraction as F
from itertools import product
from math import comb, prod


def leaf_components(cuts):
    parent = list(range(6))

    def root(i):
        while parent[i] != i:
            i = parent[i]
        return i

    edges = [(0, 4), (1, 4), (4, 5), (2, 5), (3, 5)]
    for (a, b), cut in zip(edges, cuts):
        if not cut:
            parent[root(a)] = root(b)
    return [root(i) for i in range(4)]


def supports(components, frequencies):
    blocks = sorted(set(components))
    indices = [blocks.index(c) for c in components]
    totals = [F(0)] * 3
    for colors in product(range(len(frequencies)), repeat=len(blocks)):
        a, b, c, d = (colors[i] for i in indices)
        probability = prod(frequencies[j] for j in colors)
        for j, (x, y, z) in enumerate([(b, c, d), (c, b, d), (d, b, c)]):
            if a == x and y == z and a != y:
                totals[j] += probability
    return totals


def binomial_tail(n, p, h):
    return sum(comb(n, k) * p**k * (1-p)**(n-k) for k in range(h, n+1))


def check():
    for frequencies in [(F(1, 2),) * 2, (F(1, 4),) * 4,
                        (F(1, 2), F(1, 3), F(1, 9), F(1, 18))]:
        bound = sum(p*p*(1-p) for p in frequencies)
        attained = False
        for cuts in product((False, True), repeat=5):
            true, first, second = supports(leaf_components(cuts), frequencies)
            assert first + second <= bound
            if true == 0 and min(first, second) == 0 and max(first, second) == bound:
                attained = True
        assert attained
    p = F(3, 16)
    threshold = next(h for h in range(1, 22) if binomial_tail(20, p, h) <= F(1, 100))
    assert threshold == 9
    counts = (10, 2, 1)
    assert [j for j, x in enumerate(counts) if max(counts)-x < threshold] == [0, 1]
    print("All 32 cuts checked at three frequency vectors; five-taxon cutoff is 9.")


if __name__ == "__main__":
    check()
