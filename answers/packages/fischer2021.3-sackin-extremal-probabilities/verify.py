#!/usr/bin/env python3
"""Exact independent checks from Yule leaf-splitting and labelled PDA root splits."""
from argparse import ArgumentParser
from collections import defaultdict
from fractions import Fraction as F
from functools import cache
from itertools import combinations
from math import comb, factorial, prod


@cache
def size(tree):
    return 1 if tree == () else size(tree[0]) + size(tree[1])


@cache
def sackin(tree):
    return 0 if tree == () else sackin(tree[0]) + sackin(tree[1]) + size(tree)


def grow(tree):
    """Yield one outcome per designated leaf, keeping the plane embedding."""
    if tree == ():
        yield ((), ())
    else:
        left, right = tree
        for expanded in grow(left):
            yield expanded, right
        for expanded in grow(right):
            yield left, expanded


@cache
def labelled(labels):
    """Canonical unordered binary trees on labels, by least-label root orientation."""
    if len(labels) == 1:
        return ((),)
    out = []
    for k in range(len(labels) - 1):
        for additional in combinations(labels[1:], k):
            left = (labels[0],) + additional
            right = tuple(i for i in labels if i not in left)
            out.extend((a, b) for a in labelled(left) for b in labelled(right))
    return tuple(out)


@cache
def budget(k, t):
    if t < 0 or t > 2**k:
        return F(0)
    if k == 0:
        return F(1)
    return sum(budget(k-1, a) * budget(k-1, t-a) for a in range(t+1)) / (2**k+t-1)


@cache
def labelled_yule(tree):
    if tree == ():
        return F(1)
    left, right = tree
    n = size(tree)
    return F(2, (n - 1) * comb(n, size(left))) * labelled_yule(left) * labelled_yule(right)


def check_models(max_n):
    law = {(): F(1)}
    for n in range(1, max_n + 1):
        k = n.bit_length() - 1
        q = 2**k
        t = n-q
        catalan = comb(2*n-2, n-1) // n
        assert len(law) == catalan and sum(law.values()) == 1
        low, high = min(map(sackin, law)), max(map(sackin, law))
        assert sum(sackin(z) == low for z in law) == comb(q, t)
        ymin = sum(w for z, w in law.items() if sackin(z) == low)
        ymax = sum(w for z, w in law.items() if sackin(z) == high)
        assert ymin == budget(k, t)
        pmin = F(comb(q, t), catalan)
        if n >= 2:
            assert ymax == F(2**(n-2), factorial(n-1))
            assert sum(sackin(z) == high for z in law) == 2**(n-2)
        if n <= 8:
            labelled_shapes = labelled(tuple(range(n)))
            assert len(labelled_shapes) == prod(range(1, 2*n-2, 2))
            assert sum(map(labelled_yule, labelled_shapes)) == 1
            factor = F(2**(n-1), factorial(n))
            assert all(labelled_yule(z) == factor * law[z] for z in set(labelled_shapes))
            assert F(sum(sackin(z) == low for z in labelled_shapes), len(labelled_shapes)) == pmin
        print(f"n={n:2}  shapes={len(law):6}  PDA-min={str(pmin):>12}  Yule-min={str(ymin):>15}")
        if n < max_n:
            next_law = defaultdict(F)
            for tree, mass in law.items():
                for child in grow(tree):
                    next_law[child] += mass/n
            law = next_law


def arrangement(mask, k):
    q = 2**k
    value = 1
    clustered = even = True
    for r in range(1, k+1):
        width = 2**r
        block = (1 << width) - 1
        row = [((mask >> start) & block).bit_count() for start in range(0, q, width)]
        value *= prod(width-1 + used for used in row)
        clustered &= sum(0 < used < width for used in row) <= 1
        even &= max(row) - min(row) <= 1
    return value, clustered, even


def check_arrangements(k):
    q = 2**k
    placements = [arrangement(mask, k) for mask in range(1 << q)]
    spread_order = sorted(range(q), key=lambda x: f"{x:0{k}b}"[::-1])
    for t in range(q+1):
        entries = [entry for mask, entry in enumerate(placements) if mask.bit_count() == t]
        values = [entry[0] for entry in entries]
        low, high = min(values), max(values)
        assert low == placements[(1 << t)-1][0]
        assert high == placements[sum(1 << x for x in spread_order[:t])][0]
        assert all((d == low) == clustered and (d == high) == even for d, clustered, even in entries)
        assert sum((F(1, d) for d in values), F(0)) == budget(k, t)
    print(f"checked all {1 << q} arrangements on {q} slots")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--max-leaves", type=int, default=10)
    parser.add_argument("--slot-depth", type=int, default=4)
    args = parser.parse_args()
    check_models(args.max_leaves)
    check_arrangements(args.slot_depth)
