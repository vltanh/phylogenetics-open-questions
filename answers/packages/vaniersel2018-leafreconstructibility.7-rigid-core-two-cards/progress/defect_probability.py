#!/usr/bin/env python3
"""Exact small-cubic matching check for the quantitative two-card bridge.

No Lean or probabilistic theorem prover is invoked; this only checks finite
samples exhaustively and verifies the stated rational combinatorial bound.
"""
from fractions import Fraction
from math import comb


def matchings(items):
    if not items:
        yield ()
    else:
        a = items[0]
        for j in range(1, len(items)):
            b = items[j]
            for rest in matchings(items[1:j] + items[j + 1:]):
                yield ((a, b),) + rest


def counts(pairing):
    loops = 0
    multiplicities = {}
    for s, t in pairing:
        a, b = s // 3, t // 3
        if a == b:
            loops += 1
        else:
            key = tuple(sorted((a, b)))
            multiplicities[key] = multiplicities.get(key, 0) + 1
    parallel_pairs = sum(comb(k, 2) for k in multiplicities.values())
    defective_edges = loops + sum(k for k in multiplicities.values() if k > 1)
    return loops, parallel_pairs, defective_edges


def verify(m):
    assert m % 2 == 0 and m >= 2
    sums = [0, 0, 0]
    total = 0
    for Q in matchings(list(range(3 * m))):
        total += 1
        vals = counts(Q)
        for i in range(3):
            sums[i] += vals[i]
    actual = [Fraction(x, total) for x in sums]
    theory_loops = Fraction(3 * m, 3 * m - 1)
    theory_parallel_pairs = Fraction(9 * m * (m - 1), (3*m - 1)*(3*m - 3))
    upper = theory_loops + 2 * theory_parallel_pairs
    assert actual[0] == theory_loops
    assert actual[1] == theory_parallel_pairs
    assert actual[2] <= upper <= Fraction(4)
    assert upper == Fraction(9 * m, 3 * m - 1)
    print(f'm={m}, pairings={total}, E[loops]={actual[0]}, '
          f'E[parallel edge-pairs]={actual[1]}, E[D]={actual[2]}, '
          f'bound={upper}')


if __name__ == '__main__':
    verify(2)
    verify(4)
