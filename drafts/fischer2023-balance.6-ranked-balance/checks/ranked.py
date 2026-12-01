"""Exact checks of parent-rank distances and finite Yule sampling calibration."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations_with_replacement
from math import comb, factorial
from random import Random


def histories(n):
    def extend(active, parents, count):
        if len(active) == n:
            yield parents, count
            return
        t = len(active)
        for parent, multiplicity in Counter(active).items():
            pool = list(active)
            pool.remove(parent)
            yield from extend(tuple(pool + [t, t]), parents + (parent,), count * multiplicity)
    yield from extend((1, 1), (), 1)


def matrix(ps):
    active = [1, 1]
    rows = [[2]]
    for t, r in enumerate(ps, 2):
        active.remove(r)
        active.extend([t, t])
        rows.append([sum(v <= j for v in active) for j in range(1, t + 1)])
    return rows


def score(ps):
    n = len(ps) + 2
    return sum((n - t) * (t - 1 - p) for t, p in enumerate(ps, 2))


def distance2(p, q):
    if len(p) != len(q):
        raise ValueError("ranked shapes must have the same leaf count")
    n = len(p) + 2
    bit = [0] * (n + 1)
    weighted = bit.copy()

    def add(j, v):
        idx = j
        while idx <= n:
            bit[idx] += v
            weighted[idx] += j * v
            idx += idx & -idx

    def prefix(j):
        idx = j
        total = 0
        while idx:
            total += (j + 1) * bit[idx] - weighted[idx]
            idx -= idx & -idx
        return total

    row = result = 0
    for a, b in zip(p, q):
        if a != b:
            lo, hi = sorted((a, b))
            s = 1 if b < a else -1
            row += 2 * s * (prefix(hi - 1) - prefix(lo - 1)) + hi - lo
            add(lo, s)
            add(hi, -s)
        result += row
    return result


def variance(n):
    h = F(0)
    v = F(0)
    for u in range(n - 1, 2, -1):
        h += F(1, u)
        v += (u * h)**2 * F((u+1)*(5*u*u-11*u+3), 90*u)
    return v


def check():
    rng = Random(2755)
    for n in range(2, 13):
        hist = Counter()
        fast = []
        matrices = []
        for ps, multiplicity in histories(n):
            b = score(ps)
            hist[b] += multiplicity
            if n <= 9:
                m = matrix(ps)
                direct = sum(j - x for row in m for j, x in enumerate(row[:-1], 1))
                assert direct == b
                fast.append(ps)
                matrices.append(m)
        total = sum(hist.values())
        assert total == factorial(n - 1)
        mu = F(sum(x*w for x, w in hist.items()), total)
        assert mu == F(comb(n - 1, 3), 3)
        assert F(sum(x*x*w for x,w in hist.items()), total) - mu**2 == variance(n)
        assert max(hist) == sum((j*j)//4 for j in range(1, n-1))
        if fast:
            pairs = (combinations_with_replacement(range(len(fast)), 2) if n <= 7
                     else ((rng.randrange(len(fast)), rng.randrange(len(fast))) for _ in range(300)))
            for i, j in pairs:
                direct = sum((x-y)**2 for a,b in zip(matrices[i],matrices[j]) for x,y in zip(a,b))
                assert distance2(fast[i],fast[j]) == direct
    print("All weighted ranked shapes n<=12: moments and extremal score.")
    print("Explicit matrices n<=9; every pair n<=7, random pairs at n=8,9.")


if __name__ == "__main__":
    check()
