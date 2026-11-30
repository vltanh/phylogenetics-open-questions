#!/usr/bin/env python3
"""Independent exact checks of the ordered-word likelihood identities.

Only the standard library is used. Selection sums, deletion histories and
transition rows are enumerated directly, independently of the DP recurrence.
This is finite computational evidence, not Lean kernel verification.
"""
from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from math import comb, prod
import json


def words(n):
    return product(range(2), repeat=n)


def score_table(P):
    @lru_cache(None)
    def score(x, y):
        if not y:
            return F(1)
        if not x:
            return F(0)
        return score(x[1:], y) + P[x[0]][y[0]] * score(x[1:], y[1:])
    return score


def enumerated_score(P, x, y):
    return sum((prod((P[x[i]][b] for i, b in zip(indices, y)), start=F(1))
                for indices in combinations(range(len(x)), len(y))), F(0))


def weight(pi, x):
    return prod((pi[a] for a in x), start=F(1))


def verify():
    counters = defaultdict(int)
    kernels = (
        ((F(1), F(0)), (F(0), F(1))),
        ((F(3, 4), F(1, 4)), (F(1, 3), F(2, 3))),
        ((F(0), F(1)), (F(1), F(0))),
    )
    pi = (F(2, 5), F(3, 5))
    for P in kernels:
        score = score_table(P)
        nu = tuple(sum(pi[a] * P[a][b] for a in range(2)) for b in range(2))
        for n in range(6):
            for x in words(n):
                for m in range(n + 3):
                    mass = F(0)
                    for y in words(m):
                        v = score(x, y)
                        assert v == enumerated_score(P, x, y)
                        counters['selection_vs_dp'] += 1
                        deletion_sum = sum((score(x[:i] + x[i + 1:], y)
                                            for i in range(n)), F(0))
                        assert deletion_sum == (n - m) * v
                        counters['single_deletion_consistency'] += 1
                        if m <= n:
                            assert 0 <= v / comb(n, m) <= 1
                        else:
                            assert v == 0
                        mass += v
                    assert mass == comb(n, m)
                    counters['word_mass'] += 1
            for m in range(n + 2):
                for y in words(m):
                    mass = sum((weight(pi, x) * score(x, y) for x in words(n)), F(0))
                    assert mass == comb(n, m) * weight(nu, y)
                    counters['iid_input_identity'] += 1

    for m in range(8):
        assert sum((weight(pi, y) for y in words(m)), F(0)) == 1
        for y in words(m):
            incoming = sum((weight(pi, y[:i] + (b,) + y[i:])
                            for b in range(2) for i in range(m + 1)), F(0))
            assert incoming == (m + 1) * weight(pi, y)
            counters['iid_deletion_incoming'] += 1

    for L in range(11):
        for m in range(L + 1):
            for p in (F(1, 5), F(1, 2), F(4, 5)):
                for A in (F(1), F(5, 4), F(2)):
                    D = (1 - p) * (A - 1) / p
                    C = F(1, 13)
                    left = sum((comb(L, n) * p**n * (1-p)**(L-n) * comb(n, m)
                                * C * A**m * D**(n-m)
                                for n in range(m, L+1)), F(0))
                    right = C * A**L * comb(L, m) * p**m * (1-p)**(L-m)
                    assert left == right
                    counters['binomial_thinning_eigen'] += 1
    P = kernels[1]
    score = score_table(P)
    nu = tuple(sum(pi[a] * P[a][b] for a in range(2)) for b in range(2))
    for L in range(6):
        p, A, C = F(2, 5), F(5, 4), F(1, 17)
        D = (1-p) * (A-1) / p
        for m in range(L+1):
            for y in words(m):
                left = sum((comb(L, n) * p**n * (1-p)**(L-n) * weight(pi, x)
                            * C * A**m * D**(n-m) * score(x, y)
                            for n in range(m, L+1) for x in words(n)), F(0))
                right = C * A**L * comb(L, m) * p**m * (1-p)**(L-m) * weight(nu, y)
                assert left == right
                counters['actual_word_eigenlaw'] += 1

    # Actual finite killed-deletion Markov paths, retaining repeated-word multiplicity.
    # No word-kernel formula is used in constructing these path probabilities.
    identity_score = score_table(kernels[0])
    death = F(2, 3)
    for n in range(6):
        omega = death * n + 1
        for x in words(n):
            distribution = {x: F(1)}
            length_row = {n: F(1)}
            for k in range(7):
                for m in range(n + 1):
                    for y in words(m):
                        expected = length_row.get(m, F(0)) * identity_score(x, y) / comb(n, m)
                        assert distribution.get(y, F(0)) == expected
                        counters['actual_killed_path_factorization'] += 1
                next_distribution = defaultdict(F)
                next_lengths = defaultdict(F)
                for z, probability in distribution.items():
                    m = len(z)
                    hazard = F(m + 2, m + 5)
                    next_distribution[z] += probability * (1 - (death * m + hazard) / omega)
                    for i in range(m):
                        next_distribution[z[:i] + z[i + 1:]] += probability * death / omega
                for m, probability in length_row.items():
                    hazard = F(m + 2, m + 5)
                    next_lengths[m] += probability * (1 - (death * m + hazard) / omega)
                    if m:
                        next_lengths[m - 1] += probability * death * m / omega
                distribution, length_row = next_distribution, next_lengths
    return dict(counters)


if __name__ == '__main__':
    print(json.dumps({'exact_subsequence_checks': verify(), 'lean_compiled': False}, indent=2))
