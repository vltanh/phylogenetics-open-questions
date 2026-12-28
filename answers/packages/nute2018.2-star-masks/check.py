"""Exact checks for mask weighting, exchangeable coverage and triple recovery."""
from fractions import Fraction as F
from itertools import combinations


def subsets(u):
    for k in range(len(u)+1):
        for s in combinations(sorted(u), k):
            yield frozenset(s)


def trial(n, symmetric):
    u = frozenset(range(n))
    sets = list(subsets(u))
    mass = {m: (7+len(m)**2 if symmetric else 1+sum(2**i for i in m)) for m in sets}
    total = sum(mass.values())
    p = {m: F(x, total) for m, x in mass.items()}
    q = {s: sum(p[m] for m in sets if s <= m) for s in sets}
    w = {r: sum(((-1)**(len(s)+1)/q[s] for s in subsets(r) if s), F(0)) for r in sets}
    limit = 1/((2**n-1)*p[u])

    def extremal(m, r):
        if not r:
            return F(0)
        if m == u:
            return (-1)**(len(r)+1)*limit
        if r == m:
            return (-1)**len(m)*(-1+p[u]*(2**len(m)-1)*limit)/p[m]
        return F(0)

    assert max(abs(extremal(u, b)) for b in sets) == limit
    for b in sets:
        assert sum(p[m]*w[b & m] for m in sets) == bool(b)
        assert sum(p[m]*extremal(m, b & m) for m in sets) == bool(b)
        if symmetric:
            assert w[b] == w[frozenset(range(len(b)))]
    # Arbitrary values on proper masks cancel from the highest alternating sum.
    for m in sets[:-1]:
        assert sum((-1)**len(b)*mass[b & m] for b in sets) == 0
    if n >= 3:
        for k in range(1, n):
            masks = [m for m in sets if len(m) == k]
            small = [sum(bool(m & b) for m in masks) for b in sets if len(b) == 1]
            large = [sum(bool(m & b) for m in masks) for b in sets if len(b) == n-1]
            assert max(small) < min(large)


def hierarchies(u):
    if len(u) == 1:
        yield [u]
        return
    for v in subsets(u):
        if min(u) in v and v != u:
            for left in hierarchies(v):
                for right in hierarchies(u-v):
                    yield [u]+left+right


def triples(n):
    u = frozenset(range(n))
    for tree in hierarchies(u):
        def cover(pair):
            return min((b for b in tree if b >= pair), key=len)

        distance = {}
        for i, j in combinations(u, 2):
            pair = frozenset([i, j])
            expected = cover(pair)
            score = 2
            for k in u-pair:
                triple = pair | {k}
                sister = min((frozenset(s) for s in combinations(triple, 2)),
                             key=lambda s: len(cover(s)))
                # A strict support pattern on the induced triple.
                frequency = F(1, 2) if sister == pair else F(1, 4)
                score += frequency < F(1, 3)
            assert score == len(expected)
            distance[pair] = score
        # Every nontrivial cluster must be the closed ball of a pair.
        balls = set()
        for pair, d in distance.items():
            i = min(pair)
            balls.add(frozenset(j for j in u if i == j or distance[frozenset([i, j])] <= d))
        assert balls == {b for b in tree if len(b) > 1}


if __name__ == "__main__":
    for n in range(1, 7):
        for symmetric in [False, True]:
            trial(n, symmetric)
    for n in range(3, 7):
        triples(n)
    print("Mask expectations, complete-mask bound, strict growth and triple recovery passed.")
