#!/usr/bin/env python3
"""Independent exact finite-generator checks, not a proof of the all-size theorem."""
from fractions import Fraction
from itertools import combinations
from pomo import generator, project, projected_rows, lumpability_witness, criterion, partitions


def run():
    checked = 0
    for k in range(1, 5):
        edges = list(combinations(range(k), 2))
        for mask in range(1 << len(edges)):
            q = [[0]*k for _ in range(k)]
            for j, (a, b) in enumerate(edges):
                if (mask >> j) & 1:
                    q[a][b] = q[b][a] = 1
            for N in range(2, 6):
                states, rows = generator(q, N)
                assert all(sum(row.values()) == 0 for row in rows.values())
                for f in partitions(k):
                    observed = lumpability_witness(states, rows, f) is None
                    assert observed == criterion(q, f), (q, N, f)
                    checked += 1
    # Base Q is lumpable, but its PoMo lift is not, for every tested N.
    q = [[int(a != b) for b in range(3)] for a in range(3)]
    f = (0, 0, 1)
    for N in (2, 3, 4, 10, 20):
        states, rows = generator(q, N)
        witness = lumpability_witness(states, rows, f)
        assert witness is not None
        fixed = (N, 0, 0)
        hidden = (N-1, 1, 0)
        target = (N-1, 1)
        obs = projected_rows(states, rows, f)
        assert project(fixed, f) == project(hidden, f)
        assert obs[fixed][target] == N and obs[hidden].get(target, 0) == 0
    # The obstruction also holds at arbitrarily small exact rates.
    for N in (2, 10, 20):
        eps = Fraction(1, 100*N)
        qsmall = [[eps*int(a != b) for b in range(3)] for a in range(3)]
        states, rows = generator(qsmall, N)
        obs = projected_rows(states, rows, (0, 0, 1))
        assert obs[(N, 0, 0)][(N-1, 1)] == N*eps
        assert obs[(N-1, 1, 0)].get((N-1, 1), 0) == 0
    # A genuine positive case: complete bipartite support, equal rates.
    f = (0, 0, 1, 1)
    q = [[int(f[a] != f[b]) for b in range(4)] for a in range(4)]
    for N in (2, 5, 10):
        states, rows = generator(q, N)
        assert criterion(q, f)
        assert lumpability_witness(states, rows, f) is None
    # Heterogeneous reversible matrix, unequal stationary allele weights.
    pi = [Fraction(1, 10), Fraction(2, 10), Fraction(3, 10), Fraction(4, 10)]
    q = [[Fraction(0) if a == b else Fraction((a+b)%3+1, 20)/pi[a]
          for b in range(4)] for a in range(4)]
    assert all(pi[a]*q[a][b] == pi[b]*q[b][a] for a in range(4) for b in range(4))
    for N in (2, 4, 7):
        states, rows = generator(q, N)
        for f in partitions(4):
            assert (lumpability_witness(states, rows, f) is None) == criterion(q, f)
            checked += 1
    print(f"PASS: {checked} exact generator/partition comparisons")
    print("PASS: three-allele obstruction, positive bipartite cases, reversible heterogeneous rates")

if __name__ == '__main__':
    run()
