#!/usr/bin/env python3
"""Independent exact checks; this does not invoke Lean or prove the all-n claims.

The reference moments use the source Markov root-split kernels. Small tree
statistics are computed from leaf depths, independently of the Lean recursion.
"""
from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
from math import comb, prod
from pathlib import Path


def catalan(k):
    return comb(2*k, k)//(k+1)


def odd_factorial(n):
    return prod(range(1, n+1, 2))


def yule_formula(n):
    return 2-F(2*comb(2*n-2, n-1), 4**(n-1))-sum((F(1, j*j) for j in range(1, n)), F(0))


def d_closed(n):
    return F(-1, 2)**n + sum((F(-1, 2)**(n-j)*catalan(j-1) for j in range(1, n+1)), F(0))


def pda_formula(n):
    return F(2*(2*n-1)*(n*n+3*n+8), (n+1)**2*(n+2))-4*d_closed(n)/catalan(n-1)


def pda_step(n, prev):
    return F((n-3)*(n-2)**2*(n-1), 2*n*(n+1)**2*(n+2))-F(n, 4*(2*n-3))*prev


def source_moments(limit, model):
    mean, second = [F(0)]*(limit+1), [F(0)]*(limit+1)
    for n in range(2, limit+1):
        mass = F(0)
        for k in range(1, n):
            if model == 'yule':
                p = F(1, n-1)
            else:
                p = F(comb(n, k)*odd_factorial(2*k-3)*odd_factorial(2*(n-k)-3),
                      2*odd_factorial(2*n-3))
                assert p == F(catalan(k-1)*catalan(n-k-1), catalan(n-1))
            mass += p
            mean[n] += p*(1+(mean[k]+mean[n-k])/2)
            second[n] += p*(1+mean[k]+mean[n-k]+(second[k]+second[n-k]+2*mean[k]*mean[n-k])/4)
        assert mass == 1
    return mean, [second[n]-mean[n]**2 for n in range(limit+1)], second


@lru_cache(None)
def trees(k):
    if not k:
        return ((),)
    return tuple((a, b) for i in range(k) for a in trees(i) for b in trees(k-1-i))


@lru_cache(None)
def depths(t):
    if not t:
        return (0,)
    return tuple(1+d for x in t for d in depths(x))


@lru_cache(None)
def entropy(t):
    return sum((F(d, 2**d) for d in depths(t)), F(0))


@lru_cache(None)
def collision(t):
    return sum((F(1, 4**d) for d in depths(t)), F(0))


def grow(t):
    if not t:
        return [((), ())]
    a, b = t
    return [(u, b) for u in grow(a)] + [(a, u) for u in grow(b)]


def main():
    limit = 120
    ym, yv, _ = source_moments(limit, 'yule')
    um, uv, us = source_moments(limit, 'pda')
    prev = F(0)
    for n in range(1, limit+1):
        assert yv[n] == yule_formula(n), ('Yule', n)
        assert uv[n] == pda_formula(n), ('PDA', n)
        assert um[n] == F(3*(n-1), n+1)
        assert ym[n] == sum((F(1, j) for j in range(1, n)), F(0))
        if n > 1:
            assert pda_step(n, prev) == uv[n], ('PDA step', n)
        prev = uv[n]
        assert catalan(n-1)*us[n] == catalan(n-1)-catalan(n)+catalan(n+1)-4*d_closed(n)
    print('Both exact formulas, means, PDA recurrence, and second-moment coefficients: n=1..120.')

    count = 0
    for k in range(10):
        ts = trees(k)
        assert len(ts) == len(set(ts)) == catalan(k)
        n = k+1
        m = sum((entropy(t) for t in ts), F(0))/len(ts)
        v = sum((entropy(t)**2 for t in ts), F(0))/len(ts)-m*m
        assert (m, v) == (um[n], uv[n])
        for t in ts:
            es = grow(t)
            h, q = entropy(t), collision(t)
            assert len(es) == n
            assert all(len(depths(u)) == n+1 for u in es)
            assert sum((entropy(u) for u in es), F(0)) == n*h+1
            assert sum((collision(u) for u in es), F(0)) == (n-F(1, 2))*q
            assert sum((entropy(u)**2 for u in es), F(0)) == n*h*h+2*h+q
        count += len(ts)
    print(f'Leaf-depth statistics, unique enumeration, and all leaf-growth identities: {count} plane trees, up to 10 leaves.')

    law = {(): F(1)}
    for n in range(1, 10):
        assert sum(law.values()) == 1
        m = sum((p*entropy(t) for t, p in law.items()), F(0))
        v = sum((p*entropy(t)**2 for t, p in law.items()), F(0))-m*m
        q = sum((p*collision(t) for t, p in law.items()), F(0))
        assert (m, v) == (ym[n], yv[n])
        assert q == F(comb(2*n-2, n-1), 4**(n-1))
        nxt = defaultdict(F)
        for t, p in law.items():
            for u in grow(t):
                nxt[u] += p/n
        law = dict(nxt)
    print('Direct finite leaf-growth law matches root-split law, mean, variance, and collision moment: n=1..9.')
    out = Path(__file__).with_name('values.tsv')
    out.write_text('n\tyule_mean\tyule_variance\tpda_mean\tpda_variance\n'+''.join(
        f'{n}\t{ym[n]}\t{yv[n]}\t{um[n]}\t{uv[n]}\n' for n in range(1, 21)))
    print('No Lean compilation, kernel checking, or Comparator run was performed.')


if __name__ == '__main__':
    main()
