#!/usr/bin/env python3
"""EXPERIMENTAL: check a conjectured characterization for two arbitrary forests.

This criterion is not asserted as a theorem. The missing proof gate is a general
compatible-refinement-and-gluing lemma; finite checks cannot replace it.
"""
from solver import forests, maximal_trees, below, restrict, split_compatible
from itertools import combinations
import argparse
import json
import random


def candidate(f, g):
    bs = [b for b, _ in f]
    cs = [c for c, _ in g]
    parent = list(range(len(bs) + len(cs)))
    def root(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x
    # The bipartite component-overlap graph must be acyclic.
    for i, b in enumerate(bs):
        for j, c in enumerate(cs):
            if b & c:
                x, y = root(i), root(j + len(bs))
                if x == y:
                    return False
                parent[x] = y
    # An edge cannot cut two different overlap blocks in the same component.
    for f0, opposite in ((f, cs), (g, bs)):
        for b, splits in f0:
            overlaps = [b & c for c in opposite if b & c]
            for edge in splits:
                if sum(bool(s & edge and s & (b ^ edge)) for s in overlaps) > 1:
                    return False
    # Both local trees must admit a common refinement on every overlap.
    for b, splits in f:
        for c, other in g:
            overlap = b & c
            if not overlap:
                continue
            combined = restrict(splits, b, overlap) | restrict(other, c, overlap)
            if not all(split_compatible(s, t, overlap) for s, t in combinations(combined, 2)):
                return False
    return True


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--max-n', type=int, default=5)
    p.add_argument('--random-n6', type=int, default=0)
    args = p.parse_args()
    rows = []
    for n in range(3, args.max_n + 1):
        fs, ts = forests(n), maximal_trees(n)
        masks = [sum(1 << j for j, t in enumerate(ts) if below(f, t)) for f in fs]
        checked = 0
        for i, f in enumerate(fs):
            for j in range(i, len(fs)):
                assert candidate(f, fs[j]) == bool(masks[i] & masks[j]), (n, f, fs[j])
                checked += 1
        rows.append(dict(n=n, forests=len(fs), unordered_pairs=checked, result='passed'))
    if args.random_n6:
        fs, ts = forests(6), maximal_trees(6)
        rng = random.Random(8820)
        masks = {}
        def mask(i):
            if i not in masks:
                masks[i] = sum(1 << j for j, t in enumerate(ts) if below(fs[i], t))
            return masks[i]
        for _ in range(args.random_n6):
            i, j = rng.randrange(len(fs)), rng.randrange(len(fs))
            assert candidate(fs[i], fs[j]) == bool(mask(i) & mask(j))
        rows.append(dict(n=6, sampled_pairs=args.random_n6, seed=8820, result='passed'))
    print(json.dumps(dict(status='experimental evidence only; conjecture remains open', checks=rows), indent=2))

if __name__ == '__main__':
    main()
