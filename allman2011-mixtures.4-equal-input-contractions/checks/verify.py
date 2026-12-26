#!/usr/bin/env python3
"""Independent exact-rational checks; no Lean execution or floating point."""
from fractions import Fraction as F
from itertools import product
import json


def masses(a, b, c):
    return (a*b*(1-c), a*c*(1-b), b*c*(1-a), a*b*c,
            1-a*b-a*c-b*c+2*a*b*c)


def alpha_of(m, u):
    A, B, C, D, E = m
    return u*(E*(D-u)-A*C)/(B*(D-u)-C*u)


def admissible(m, u):
    A, B, C, D, E = m
    return 0 < u < A*B/E or D-A*C/E < u < D


def reconstruct(m, u, alpha):
    A, B, C, D, E = m
    v, beta = D-u, A-alpha
    return ((u+alpha)*(u+B)/u, u/(u+B), u/(u+alpha),
            v/(v+C), v/(v+beta))


def mixed_masses(p):
    t, x, y, z, w = p
    l, r = masses(F(1), x, y), masses(z, F(1), w)
    return tuple(t*a+(1-t)*b for a, b in zip(l, r))


def transition(pi, t, i, j):
    return t*int(i == j)+(1-t)*pi[j]


def pruning(pi, a, b, c, i, j, k):
    # Actual hidden-root Markov sum, independently of the five partition masses.
    return sum(pi[s]*transition(pi, a, s, i)*transition(pi, b, s, j)
               * transition(pi, c, s, k) for s in range(len(pi)))


def partition_law(pi, m, i, j, k):
    A, B, C, D, E = m
    return (A*int(i == j)*pi[i]*pi[k]
            + B*int(i == k)*pi[i]*pi[j]
            + C*int(j == k)*pi[i]*pi[j]
            + D*int(i == j == k)*pi[i]
            + E*pi[i]*pi[j]*pi[k])


def matrix_rank(M):
    a = [list(row) for row in M]
    rank = 0
    for col in range(len(a[0])):
        pivot = next((r for r in range(rank, len(a)) if a[r][col]), None)
        if pivot is None:
            continue
        a[rank], a[pivot] = a[pivot], a[rank]
        scale = a[rank][col]
        a[rank] = [x/scale for x in a[rank]]
        for r in range(len(a)):
            if r != rank:
                fac = a[r][col]
                a[r] = [x-fac*y for x, y in zip(a[r], a[rank])]
        rank += 1
    return rank


def main():
    counts = dict(star_parameters=0, decompositions=0, markov_pattern_checks=0,
                  general_mass_vectors=0, interval_checks=0, emission_rank_checks=0)
    pi_vectors = [(F(1, 2), F(1, 2)), (F(1, 3), F(2, 3)),
                  (F(1, 6), F(1, 3), F(1, 2)),
                  (F(1, 10), F(2, 10), F(3, 10), F(4, 10))]
    for a, b, c in product((F(1, 4), F(1, 2), F(3, 4)), repeat=3):
        m = masses(a, b, c)
        A, B, C, D, E = m
        assert min(m) > 0 and sum(m) == 1
        assert E*D-A*(B+C) == a*b*c*(1-a)*(1-b)
        assert 0 < A*B/E < D-A*C/E < D
        counts['star_parameters'] += 1
        for t in (F(1, 4), F(1, 2), F(3, 4)):
            for u in (t*A*B/E, D-t*A*C/E):
                alpha = alpha_of(m, u)
                p = reconstruct(m, u, alpha)
                assert 0 < alpha < A and all(0 < x < 1 for x in p)
                assert mixed_masses(p) == m
                wt, x, y, z, w = p
                assert wt*x*y == u and wt*x*(1-y) == alpha
                assert reconstruct(m, wt*x*y, wt*x*(1-y)) == p
                counts['decompositions'] += 1
                for pi in pi_vectors:
                    for i, j, k in product(range(len(pi)), repeat=3):
                        target = pruning(pi, a, b, c, i, j, k)
                        mixture = (wt*pruning(pi, F(1), x, y, i, j, k)
                                   +(1-wt)*pruning(pi, z, F(1), w, i, j, k))
                        assert target == mixture == partition_law(pi, m, i, j, k)
                        counts['markov_pattern_checks'] += 1
    # Verify the stronger general-mass theorem, including excluded gap and pole points.
    for ints in product(range(1, 6), repeat=5):
        total = sum(ints)
        m = tuple(F(x, total) for x in ints)
        A, B, C, D, E = m
        if E*D <= A*(B+C):
            continue
        counts['general_mass_vectors'] += 1
        probes = {D*F(j, 20) for j in range(1, 20)}
        probes.update((A*B/E, D-A*C/E, B*D/(B+C)))
        for u in probes:
            counts['interval_checks'] += 1
            den = B*(D-u)-C*u
            if den == 0:
                assert not admissible(m, u)
                assert E != A*B/u
                continue
            alpha = alpha_of(m, u)
            assert (0 < alpha < A) == admissible(m, u)
            assert E == alpha*B/u+(A-alpha)*C/(D-u)
            if admissible(m, u):
                p = reconstruct(m, u, alpha)
                assert all(0 < x < 1 for x in p)
                assert mixed_masses(p) == m
    for pi in pi_vectors:
        M = [[partition_law(pi, tuple(F(int(t == s)) for t in range(5)), i, j, k)
              for s in range(5)]
             for i, j, k in product(range(len(pi)), repeat=3)]
        expected = 4 if pi == (F(1, 2), F(1, 2)) else 5
        assert matrix_rank(M) == expected
        counts['emission_rank_checks'] += 1
    print(json.dumps({'status': 'passed', 'arithmetic': 'exact rational', **counts}, indent=2))


if __name__ == '__main__':
    main()
