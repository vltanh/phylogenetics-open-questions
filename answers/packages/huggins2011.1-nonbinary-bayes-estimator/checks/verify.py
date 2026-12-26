#!/usr/bin/env python3
"""Independent exact-arithmetic check; Python standard library only."""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from pathlib import Path

N = 6
SPLITS = tuple(s for s in range(64) if s & 1 == 0 and 2 <= s.bit_count() <= 4)
PAIRS = tuple(combinations(range(N), 2))
TARGET = (6, 14)
CLASS_A = ((6, 14, 30), (6, 14, 46), (6, 14, 48))
CLASS_B = ((6, 24, 30), (6, 40, 46), (6, 48, 54))


def compatible(s, t):
    return s & t in (0, s, t)


def all_trees():
    return [c for k in range(4) for c in combinations(SPLITS, k)
            if all(compatible(s, t) for s, t in combinations(c, 2))]


def path_vector(tree):
    return tuple(2 + sum(((s >> i) & 1) != ((s >> j) & 1) for s in tree)
                 for i, j in PAIRS)


def loss(t, u):
    return sum((x-y)**2 for x, y in zip(path_vector(t), path_vector(u)))


def costs(tree):
    return sum(loss(tree, u) for u in CLASS_A), sum(loss(tree, u) for u in CLASS_B)


def risk(q, tree):
    a, b = costs(tree)
    return (q*a + (1-q)*b)/3


def verify():
    trees = all_trees()
    binary = [t for t in trees if len(t) == 3]
    assert len(SPLITS) == 25 and len(trees) == 236 and len(binary) == 105
    assert len(set(CLASS_A + CLASS_B)) == 6
    assert all(t in binary for t in CLASS_A + CLASS_B)
    assert TARGET in trees and TARGET not in binary
    assert costs(TARGET) == (24, 39)
    assert all(costs(t) == (16, 43) for t in CLASS_A)
    assert all(costs(t) == (43, 32) for t in CLASS_B)
    for t in trees:
        a, b = costs(t)
        assert 7*a + 19*b >= 909
        assert a + 2*b >= 102
        if t != TARGET:
            assert 8*a + 21*b > 1011
            assert 2*a + 5*b >= 246
    for q, ties in [(Fraction(7, 26), (TARGET,) + CLASS_B),
                    (Fraction(1, 3), (TARGET,) + CLASS_A)]:
        assert {t for t in trees if risk(q, t) == risk(q, TARGET)} == set(ties)
    q = Fraction(2, 7)
    gap = min(risk(q, t) - risk(q, TARGET) for t in trees if t != TARGET)
    assert gap == Fraction(1, 7)
    counts = Counter(costs(t) for t in trees)
    print(f"Verified: {len(trees)} trees, {len(binary)} binary; {len(counts)} cost pairs.")
    print("Unique interval: 7/26 < q < 1/3; exact gap at q=2/7: 1/7.")
    return trees, counts


if __name__ == '__main__':
    _, counts = verify()
    import argparse
    parser = argparse.ArgumentParser()
    parser.add_argument('--table', action='store_true', help='print exhaustive cost table')
    args = parser.parse_args()
    if args.table:
        print('costA\tcostB\tnumber_of_trees')
        for (a, b), count in sorted(counts.items()):
            print(f'{a}\t{b}\t{count}')
