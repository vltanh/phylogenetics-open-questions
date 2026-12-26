#!/usr/bin/env python3
"""Exact independent check: execute NJ reductions on original-pair basis vectors.

This is supplementary finite checking, not a substitute for the uncompiled
universal Lean draft. Python standard library only; no floating point.
"""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
import json


def pair(a, b):
    return tuple(sorted((a, b), key=repr))


def join(a, b):
    return pair(a, b)


def leaf(t):
    return isinstance(t, int)


@lru_cache(None)
def profile(t):
    if leaf(t):
        return {t: F(1)}
    a, b = t
    return {i: w / 2 for c in (a, b) for i, w in profile(c).items()}


@lru_cache(None)
def stats(t):
    if leaf(t):
        return F(1), F(0)
    qa, _ = stats(t[0])
    qb, _ = stats(t[1])
    return (qa + qb) / 4, qa * qb / 4


def linear(*terms):
    out = {}
    for scalar, vec in terms:
        for ij, x in vec.items():
            out[ij] = out.get(ij, F(0)) + scalar * x
    return {ij: x for ij, x in out.items() if x}


def cross(a, b):
    return {pair(i, j): x * y for i, x in profile(a).items()
            for j, y in profile(b).items()}


def correction(a):
    return {} if leaf(a) else linear((F(1, 2), cross(*a)))


def closed(a, b):
    return linear((1, cross(a, b)), (-1, correction(a)), (-1, correction(b)))


def inner(a, b):
    return sum((x * b.get(ij, 0) for ij, x in a.items()), F(0))


def variance(a, b):
    qa, va = stats(a)
    qb, vb = stats(b)
    return qa * qb + va + vb


def check_state(active, dist, counts):
    pairs = list(combinations(active, 2))
    for a, b in pairs:
        c = dist[pair(a, b)]
        assert c == closed(a, b), (active, a, b, c, closed(a, b))
        l1 = sum(abs(x) for x in c.values())
        e2 = inner(c, c)
        assert l1 == 1 + F(not leaf(a), 2) + F(not leaf(b), 2)
        assert e2 == variance(a, b)
        if not (leaf(a) and leaf(b)):
            assert e2 <= F(3, 4)
        for rho in (F(0), F(1, 13), F(1, 6), F(1, 2), F(1)):
            envelope = (1-rho)*e2 + rho*l1*l1
            if not (leaf(a) and leaf(b)):
                assert envelope <= F(3, 4) + F(13, 4)*rho
                if rho <= F(1, 13):
                    assert envelope <= 1
        counts['pair_forms'] += 1
    for (a, b), (c, d) in combinations(pairs, 2):
        shared = set((a, b)) & set((c, d))
        expected = sum((stats(t)[1] for t in shared), F(0))
        assert inner(dist[pair(a, b)], dist[pair(c, d)]) == expected
        counts['covariances'] += 1


def exhaustive(n, counts):
    active = tuple(range(n))
    dist = {pair(i, j): {pair(i, j): F(1)} for i, j in combinations(active, 2)}
    seen = set()

    def visit(active, dist):
        if active in seen:
            return
        seen.add(active)
        check_state(active, dist, counts)
        if len(active) <= 3:
            return
        for a, b in combinations(active, 2):
            c = join(a, b)
            remain = tuple(t for t in active if t != a and t != b)
            nd = {pair(i, j): dist[pair(i, j)] for i, j in combinations(remain, 2)}
            for k in remain:
                nd[pair(c, k)] = linear(
                    (F(1, 2), dist[pair(a, k)]),
                    (F(1, 2), dist[pair(b, k)]),
                    (F(-1, 2), dist[pair(a, b)]))
            counts['transitions'] += 1
            visit(tuple(sorted(remain + (c,), key=repr)), nd)

    visit(active, dist)
    return len(seen)


def balanced(height, start=0):
    if not height:
        return start
    return join(balanced(height-1, start), balanced(height-1, start + 2**(height-1)))


def comb(steps):
    t = 0
    for i in range(1, steps+1):
        t = join(t, i)
    return t


def families():
    for n in range(0, 40):
        q, v = stats(comb(n))
        assert q == F(1, 3) + F(2, 3) * F(1, 4)**n
        if n:
            assert v == F(1, 12) + F(1, 6)*F(1, 4)**(n-1)
            assert q+v >= F(5, 12)
    for n in range(0, 10):
        q, v = stats(balanced(n))
        assert q == F(1, 2)**n
        if n:
            assert v == F(1, 4)**n
    a = balanced(2)
    assert variance(a, 10) == F(5, 16)
    assert variance(join(a, 11), 10) == F(3, 8)


def correlation_witness():
    a, b = (0, 1), (2, 3)
    c = closed(a, b)
    indices = tuple(c)
    signs = {ij: (1 if c[ij] > 0 else -1) for ij in c}
    for rho in (F(0), F(1, 20), F(1, 13), F(1, 12), F(1)):
        k = {(i, j): (1-rho if i == j else 0) + rho*signs[i]*signs[j]
             for i in indices for j in indices}
        assert all(k[i, i] == 1 for i in indices)
        assert all(abs(k[i, j]) == rho for i in indices for j in indices if i != j)
        val = sum(c[i]*c[j]*k[i, j] for i in indices for j in indices)
        assert val == F(3, 4) + F(13, 4)*rho
        assert (val <= 1) == (rho <= F(1, 13))
        for seed in range(10):
            x = {i: F((idx+1)*(seed+3) % 13 - 6, 7) for idx, i in enumerate(indices)}
            qf = sum(x[i]*x[j]*k[i, j] for i in indices for j in indices)
            factor = (1-rho)*sum(y*y for y in x.values()) + rho*sum(signs[i]*x[i] for i in indices)**2
            assert qf == factor and factor >= 0


def main():
    counts = dict(pair_forms=0, covariances=0, transitions=0)
    forests = {str(n): exhaustive(n, counts) for n in range(3, 8)}
    families()
    correlation_witness()
    print(json.dumps(dict(status='all exact checks passed', forests=forests, **counts,
                         arithmetic='fractions.Fraction; no floating point',
                         lean_compiled=False), indent=2))


if __name__ == '__main__':
    main()
