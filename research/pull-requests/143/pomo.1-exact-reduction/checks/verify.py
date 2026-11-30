#!/usr/bin/env python3
"""Independent exact-rational checks of the PoMo sampling rank theorem.

Build every entry from an actual allele-frequency vector and an ordered
word. Gaussian elimination is independent of the Vandermonde proof.
Only Python's standard library is used.
"""
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, prod
import json


def populations(q, n):
    out = []
    for a in range(q):
        out.append(tuple(F(int(b == a)) for b in range(q)))
    # Match the Lean index order: frequency index first, allele pair second.
    for i in range(1, n):
        for a, b in combinations(range(q), 2):
            out.append(tuple(F(i, n) if c == a else
                             F(n-i, n) if c == b else F(0) for c in range(q)))
    return out


def words(q, k):
    return [tuple([a] * k) for a in range(q)] + [
        tuple([a] * j + [b] * (k-j))
        for j in range(1, k) for a, b in combinations(range(q), 2)]


def table(q, n, k, full=False):
    ww = list(product(range(q), repeat=k)) if full else words(q, k)
    return [[prod((x[a] for a in w), start=F(1)) for w in ww]
            for x in populations(q, n)]


def rank(matrix):
    a = [row[:] for row in matrix]
    m, n = len(a), len(a[0]) if a else 0
    r = 0
    for c in range(n):
        p = next((i for i in range(r, m) if a[i][c]), None)
        if p is None:
            continue
        a[r], a[p] = a[p], a[r]
        pivot = a[r][c]
        a[r] = [v / pivot for v in a[r]]
        for i in range(r+1, m):
            if a[i][c]:
                scale = a[i][c]
                a[i] = [v - scale*u for v, u in zip(a[i], a[r])]
        r += 1
        if r == m:
            break
    return r


def determinant(matrix):
    a = [row[:] for row in matrix]
    n = len(a)
    det = F(1)
    for c in range(n):
        p = next((i for i in range(c, n) if a[i][c]), None)
        if p is None:
            return F(0)
        if p != c:
            a[c], a[p] = a[p], a[c]
            det = -det
        pivot = a[c][c]
        det *= pivot
        for i in range(c+1, n):
            scale = a[i][c] / pivot
            for j in range(c+1, n):
                a[i][j] -= scale*a[c][j]
            a[i][c] = F(0)
    return det


def mul(a, b):
    return [[sum((x*y for x, y in zip(row, col)), F(0))
             for col in zip(*b)] for row in a]


def main():
    counts = dict(canonical_rank_cases=0, full_word_rank_cases=0,
                  minor_determinants=0, split_determinants=0,
                  full_column_classes=0)
    for q in range(2, 6):
        for n in range(2, 8):
            for k in range(1, 10):
                a = table(q, n, k)
                expected = q + comb(q, 2)*min(n-1, k-1)
                assert rank(a) == expected, (q, n, k)
                counts['canonical_rank_cases'] += 1
                # The first m grid points/word powers on every allele edge.
                m = min(n-1, k-1)
                chosen = q + comb(q, 2)*m
                sub = [row[:chosen] for row in a[:chosen]]
                x = [F(i, n) for i in range(1, m+1)]
                delta = prod((v*(1-v)**(k-m) for v in x), start=F(1))
                delta *= prod((x[j]-x[i] for i in range(m)
                              for j in range(i+1, m)), start=F(1))
                assert determinant(sub) == delta**comb(q, 2), (q, n, k)
                assert delta > 0
                counts['minor_determinants'] += 1
    for q in range(2, 5):
        for n in range(2, 6):
            for k in range(1, 5):
                full = table(q, n, k, full=True)
                canonical = table(q, n, k)
                cols = set(zip(*canonical))
                zero = (F(0),)*len(full)
                for col in zip(*full):
                    assert col == zero or col in cols
                    counts['full_column_classes'] += 1
                assert rank(full) == q+comb(q, 2)*min(n-1, k-1)
                counts['full_word_rank_cases'] += 1
    for q in range(2, 5):
        for n in range(2, 6):
            e = table(q, n, n)
            d = len(e)
            weights = [F(i+1, d*(d+1)//2) for i in range(d)]
            # A positive stochastic, nonsingular central kernel.
            p = [[F(2, 3)*int(i == j) + F(1, 3)*weights[j]
                  for j in range(d)] for i in range(d)]
            dp = [[weights[i]*v for v in row] for i, row in enumerate(p)]
            f = mul(mul(list(map(list, zip(*e))), dp), e)
            assert determinant(f) == determinant(e)**2*prod(weights)*determinant(p)
            assert rank(f) == d
            counts['split_determinants'] += 1
    print(json.dumps({'status': 'passed', 'counts': counts}, indent=2))


if __name__ == '__main__':
    main()
