#!/usr/bin/env python3
"""Exact finite reference calculations for joint gene-root optimization.

No external Python packages are required. All probabilities are rational.
Tree comparison uses clades; alternative roots are independently enumerated
as all rooted trees with the same unrooted split system.
"""
from __future__ import annotations

import argparse
from collections import defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
import json

Q = Fraction


def canonical(t):
    return t if isinstance(t, int) else tuple(sorted(map(canonical, t), key=repr))


def leaves(t):
    return frozenset((t,)) if isinstance(t, int) else leaves(t[0]) | leaves(t[1])


def clades(t):
    return () if isinstance(t, int) else (leaves(t),) + clades(t[0]) + clades(t[1])


def triplet(t, labels):
    """Return the sister pair of a literal rooted tree on three chosen labels."""
    for c in sorted(clades(t), key=len):
        hit = c.intersection(labels)
        if len(hit) == 2:
            return tuple(sorted(hit))
    raise ValueError("Input must be binary and contain all three distinct labels")


def unrooted_splits(t):
    universe = leaves(t)
    return tuple(sorted({min(tuple(sorted(c)), tuple(sorted(universe - c)))
                         for c in clades(t) if 2 <= len(c) <= len(universe) - 2}))


@lru_cache(None)
def rooted_trees(labels):
    if len(labels) == 1:
        return (labels[0],)
    out = []
    for size in range(1, len(labels)):
        for a in combinations(labels, size):
            if labels[0] not in a:
                continue
            b = tuple(x for x in labels if x not in a)
            out.extend((s, t) for s in rooted_trees(a) for t in rooted_trees(b))
    return tuple(out)


@lru_cache(None)
def rooted_profiles(n):
    labels = tuple(range(n))
    triples = tuple(combinations(labels, 3))
    by_split = defaultdict(list)
    profiles = {}
    for t in rooted_trees(labels):
        v = tuple(triplet(t, q) for q in triples)
        profiles[canonical(t)] = v
        by_split[unrooted_splits(t)].append(v)
    return triples, profiles, dict(by_split)


@lru_cache(None)
def optimized_score(candidate, gene):
    n = len(leaves(candidate))
    if leaves(candidate) != leaves(gene) or leaves(candidate) != frozenset(range(n)):
        raise ValueError("Reference implementation uses the complete labels 0,...,n-1")
    _, profiles, groups = rooted_profiles(n)
    target = profiles[canonical(candidate)]
    return max(sum(x == y for x, y in zip(target, v))
               for v in groups[unrooted_splits(gene)])


def quartet(q, r):
    a, b, c, d = ((0, 1, 2, 3), (0, 2, 1, 3), (0, 3, 1, 2))[q]
    return (((a, b), (c, d)), (a, (b, (c, d))),
            (b, (a, (c, d))), (c, (d, (a, b))), (d, (c, (a, b))))[r]


def weighted_best(a, r, g):
    triples = tuple(combinations(range(4), 3))
    target = quartet(0, r)
    return max(sum((a if 0 in q else 1) *
                   (triplet(target, q) == triplet(quartet(g, j), q))
                   for q in triples) for j in range(5))


def forest_key(fs):
    return tuple(sorted(map(canonical, fs), key=repr))


@lru_cache(None)
def root_law(fs):
    """Uniform unordered-pair Kingman merger process until one lineage remains."""
    if len(fs) == 1:
        return ((fs[0], Q(1)),)
    result = defaultdict(Q)
    pairs = tuple(combinations(range(len(fs)), 2))
    for i, j in pairs:
        after = forest_key([x for k, x in enumerate(fs) if k not in (i, j)] +
                           [canonical((fs[i], fs[j]))])
        for gene, mass in root_law(after):
            result[gene] += mass / len(pairs)
    return tuple(result.items())


FIVE_TRUTH = (((0, 1), 2), (3, 4))
FIVE_COMPETITOR = (0, (1, (2, (3, 4))))
LEFT_FORESTS = (((0, 1), 2), (((0, 1), 2),), (0, 1, 2),
                ((0, 1), 2), (((0, 1), 2),), ((0, 2), 1),
                (((0, 2), 1),), ((1, 2), 0), (((1, 2), 0),))
RIGHT_FORESTS = ((3, 4), ((3, 4),))
ROOT_GAP_TABLE = ((Q(8, 3), Q(0)), (Q(0), Q(0)),
                  (Q(34, 15), Q(-2, 3)), (Q(8, 3), Q(0)),
                  (Q(0), Q(0)), (Q(5, 3), Q(-1)),
                  (Q(-1), Q(-1)), (Q(1), Q(-1)), (Q(-1), Q(-1)))


def left_weights(u, x):
    one = u * (x - x**3) / 2
    two = u * (2 - 3*x + x**3) / 6
    return ((1-u)*x, (1-u)*(1-x), u*x**3,
            one, two, one, two, one, two)


def five_law(u, x, y):
    if not all(0 <= v <= 1 for v in (u, x, y)):
        raise ValueError("Survival parameters must lie in [0,1]")
    result = defaultdict(Q)
    for fs, pl in zip(LEFT_FORESTS, left_weights(u, x)):
        for gs, pr in zip(RIGHT_FORESTS, (y, 1-y)):
            for t, mass in root_law(forest_key(fs + gs)):
                result[t] += pl * pr * mass
    return dict(result)


def expected_score(candidate, law):
    return sum(mass * optimized_score(canonical(candidate), canonical(gene))
               for gene, mass in law.items())


def gap_polynomial(u, x, y):
    return (40*x*y + u*(15*x*y - 11*x**3*y - 10)) / 15


def newick(t):
    return str(t) if isinstance(t, int) else f"({newick(t[0])},{newick(t[1])})"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    q = commands.add_parser("quartet", help="all exact scores and maximizers from three counts")
    q.add_argument("counts", type=int, nargs=3)
    f = commands.add_parser("five", help="exact five-taxon MSC root-optimization comparison")
    f.add_argument("--u", type=Q, default=Q(1, 60))
    f.add_argument("--x", type=Q, default=Q(1, 2))
    f.add_argument("--y", type=Q, default=Q(1, 2))
    args = parser.parse_args()
    if args.command == "quartet":
        if min(args.counts) < 0:
            parser.error("counts must be nonnegative")
        total = sum(args.counts)
        scores = {(q, r): (total + 3*args.counts[q] if r == 0
                           else 3*total + args.counts[q])
                  for q in range(3) for r in range(5)}
        value = max(scores.values())
        print(json.dumps({"total_loci": total, "optimal_score": value,
                          "maximizers": [{"quartet": q, "root": r,
                                           "tree": newick(quartet(q, r)) + ";"}
                                          for (q, r), v in scores.items() if v == value]}, indent=2))
    else:
        law = five_law(args.u, args.x, args.y)
        truth = expected_score(FIVE_TRUTH, law)
        competitor = expected_score(FIVE_COMPETITOR, law)
        assert sum(law.values()) == 1 and min(law.values()) >= 0
        assert competitor - truth == gap_polynomial(args.u, args.x, args.y)
        print(json.dumps({"u": str(args.u), "x": str(args.x), "y": str(args.y),
                          "true_tree": newick(FIVE_TRUTH) + ";",
                          "competing_tree": newick(FIVE_COMPETITOR) + ";",
                          "true_expected_score": str(truth),
                          "competing_expected_score": str(competitor),
                          "advantage": str(competitor - truth),
                          "normalized_probability_mass": str(sum(law.values()))}, indent=2))


if __name__ == "__main__":
    main()
