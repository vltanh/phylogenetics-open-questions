"""Exact checks for the graph words, support partition and decoded cut."""

from fractions import Fraction
from itertools import combinations, product
from random import Random

from gapcut import benchmark, blocks, decode, score, uncut, words


def partitions(n, prefix=()):
    if len(prefix) == n:
        yield prefix
        return
    for a in range(max(prefix, default=-1)+2):
        yield from partitions(n, prefix+(a,))


def verify(n, edges, g, x):
    b, m = blocks(n, g)
    q = sum(i == j for i, j in zip(x[:n], x[n:]))
    sizes = {i: x.count(i) for i in set(x)}
    slack = sum(n+q-sizes[i] for i in x)
    assert all(z <= n+q for z in sizes.values())
    gap = 2*g*sum(i != j for i, j in combinations(x, 2))
    assert gap+m*q == 2*g*n*n+g*slack
    z = uncut(edges, x)
    losses = [uncut(edges, [c == i for i in x[:n]]) for c in x]
    assert sum(losses) <= 2*n*z+3*slack
    w = uncut(edges, decode(edges, x))
    assert w == min(losses)
    lower = gap+m*q+b*z
    assert 2*g*n*n + b*w <= lower
    return lower


def exercise(n, edges, h, d):
    g = h(d)
    b, _ = blocks(n, g)
    data = words(n, edges, g, d)
    for cut in product((False, True), repeat=n):
        aln = benchmark(data, cut, d)
        cost = score(aln, h)
        assert cost == 2*g*n*n + b*uncut(edges, cut)
        assert cost == verify(n, edges, g, list(cut)+[not z for z in cut])
    rng = Random(927)
    for _ in range(20):
        width = len(data[0])+rng.randrange(15)
        rows = []
        for s in data:
            gaps = set(rng.sample(range(width), width-len(s)))
            it = iter(s)
            rows.append("".join("-" if j in gaps else next(it) for j in range(width)))
        rows = ["".join(r) for r in zip(*(c for c in zip(*rows) if set(c) != {"-"}))]
        sups = [tuple(i for i, c in enumerate(row) if c != "-") for row in rows]
        assert [s.replace("-", "") for s in rows] == data
        assert score(rows, h) >= verify(n, edges, g, sups)


def maxcut(n, edges):
    return max(len(edges)-uncut(edges, z) for z in product((0, 1), repeat=n))


def regularize(n, edges):
    opt = maxcut(n, edges)
    for _ in range(2):
        low = [i for i in range(n) if sum(i in e for e in edges) < 3]
        edges = edges + [(i+n, j+n) for i, j in edges] + [(i, i+n) for i in low]
        n *= 2
        opt = 2*opt+len(low)
        assert maxcut(n, edges) == opt
    assert all(sum(i in e for e in edges) == 3 for i in range(n))


if __name__ == "__main__":
    regularize(3, [(0, 1), (1, 2)])
    k4 = list(combinations(range(4), 2))
    for p in partitions(8):
        verify(4, k4, Fraction(3, 2), p)
    exercise(4, k4, lambda j: Fraction(3, 2) if j == 2 else 4, 2)
    prism = [(0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (3, 5), (0, 3), (1, 4), (2, 5)]
    exercise(6, prism, lambda j: 2, 1)
    exercise(6, prism, lambda j: 2+min(j-1, 5), 1)
    exercise(6, prism, lambda j: max(Fraction(1, 2), Fraction(7, 2)-j), 3)
    assert score(["A---C", "AT-TC"], lambda j: j*j) == 4
    print("Graph words, partitions, gap projections and cut bounds agree.")
