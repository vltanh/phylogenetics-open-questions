#!/usr/bin/env python3
"""Evaluate the split formulas on fully observed sites, with optional prefix pruning."""
from functools import lru_cache
from fractions import Fraction as F
from itertools import permutations, combinations


def evaluate(law, method='A', prune=False):
    if method not in ('A', 'M', 'S') or not law or sum(law.values()) != 1:
        raise ValueError('Use A, M or S and a probability law.')
    n = len(next(iter(law)))
    if n < 4 or any(len(z) != n or p < 0 for z, p in law.items()):
        raise ValueError('Use a nonnegative law with a fixed taxon set of size at least four.')
    taxa = frozenset(range(n))

    def aggregate(values):
        seq = sorted(values)
        if method == 'M':
            return seq[-1]
        if method == 'S':
            return seq[1]
        return sum(seq, F()) / len(seq)

    @lru_cache(None)
    def q(a, b, c, d):
        return sum((F(p) for s, p in law.items() if s[a] == s[b] != s[c] == s[d]), F())

    @lru_cache(None)
    def pair(a, b):
        i, j = sorted(a)
        if len(b) == 2:
            return q(i, j, *sorted(b))
        return max(F(), aggregate((q(i, j, x, y) - q(x, y, z, i) +
            q(z, i, j, x) - q(j, x, y, z) + q(y, z, i, j))/2
            for x, y, z in permutations(b, 3)))

    def differences(a, b):
        return aggregate(pair(a-{i}, b) - pair(a-{i}, b|{i}) for i in a)

    @lru_cache(None)
    def six(a, b):
        return min(differences(a, b), differences(b, a))

    def weight(a, b):
        if len(a) == 2:
            return pair(a, b)
        if len(b) == 2:
            return pair(b, a)
        return min(six(frozenset(x), frozenset(y))
                   for x in combinations(a, 3) for y in combinations(b, 3))

    def allowed(a, b):
        # Restrict a complete split to the prefixes on which both sides exist.
        for end in range(n, 3, -1):
            if len(a) < 2 or len(b) < 2:
                break
            if weight(a, b) == 0:
                return False
            a, b = a-{end-1}, b-{end-1}
        return True

    rows = {}
    for size in range(2, n-1):
        for rest in combinations(range(1, n), size-1):
            a = frozenset((0, *rest))
            b = taxa-a
            if not prune or allowed(a, b):
                rows[a] = weight(a, b)

    def residual(i, j, k):
        triplet = sum((F(p) for s, p in law.items() if s[i] != s[j] == s[k]), F())
        return triplet - sum(w for a, w in rows.items() if (i in a) != (j in a) == (k in a))

    trivial = [min(residual(i, j, k) for j, k in combinations(taxa-{i}, 2)) for i in range(n)]
    return rows, trivial, sum(trivial, F()) / n
