#!/usr/bin/env python3
"""Exact STAR-UPGMA on rooted quartets; uniform ties at each merge.

The mathematical guarantees in this package concern two independent loci.
The routine can also evaluate other finite locus counts, without extending those
guarantees.  All arithmetic and output probabilities are exact rationals.
"""
from collections import defaultdict
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, combinations_with_replacement
from math import factorial, prod


def join(a, b):
    return tuple(sorted((a, b), key=repr))


@cache
def leaves(tree):
    return frozenset([tree]) if isinstance(tree, int) else leaves(tree[0]) | leaves(tree[1])


@cache
def topologies(labels):
    if len(labels) == 1:
        return labels
    result = []
    for k in range(len(labels) - 1):
        for tail in combinations(labels[1:], k):
            left = (labels[0],) + tail
            right = tuple(v for v in labels if v not in left)
            result.extend(join(a, b) for a in topologies(left) for b in topologies(right))
    return tuple(sorted(result, key=repr))


TREES = topologies((0, 1, 2, 3))
PAIRS = tuple(combinations(range(4), 2))


def depth(tree, a, b):
    for child in tree:
        if a in leaves(child) and b in leaves(child):
            return 1 + depth(child, a, b)
    return 0


DEPTHS = tuple(tuple(depth(t, *p) for p in PAIRS) for t in TREES)


def distances(tree_index, a):
    return tuple((Q(1), a, Q(0))[d] for d in DEPTHS[tree_index])


def minimum_mass(values, target):
    low = min(values)
    return Q(1, sum(v == low for v in values)) if values[target] == low else Q(0)


def target_mass(d, balanced=False):
    """Closed two-step formula; independently checked against recursive UPGMA."""
    after_ab = (d[1] + d[3], d[2] + d[4], 2 * d[5])
    if not balanced:
        return minimum_mass(d, 0) * minimum_mass(after_ab, 0)
    after_cd = (d[1] + d[2], d[3] + d[4], 2 * d[0])
    return (minimum_mass(d, 0) * minimum_mass(after_ab, 2)
            + minimum_mass(d, 5) * minimum_mass(after_cd, 2))


def upgma(d):
    """Output law on literal rooted trees, choosing uniform minimum pairs."""
    def distance(a, b):
        return (sum(d[PAIRS.index(tuple(sorted((x, y))))]
                    for x in leaves(a) for y in leaves(b))
                / len(leaves(a)) / len(leaves(b)))

    def step(clusters):
        if len(clusters) == 1:
            return {clusters[0]: Q(1)}
        candidate = [(distance(clusters[i], clusters[j]), i, j)
                     for i, j in combinations(range(len(clusters)), 2)]
        value = min(v for v, _, _ in candidate)
        choices = [(i, j) for v, i, j in candidate if v == value]
        out = defaultdict(Q)
        for i, j in choices:
            following = tuple(t for k, t in enumerate(clusters) if k not in (i, j))
            following += (join(clusters[i], clusters[j]),)
            for t, probability in step(following).items():
                out[t] += probability / len(choices)
        return dict(out)

    return step(tuple(range(4)))


@cache
def ancestral_law(forest):
    """Choose every possible lineage pair uniformly until a tree remains."""
    if len(forest) == 1:
        return {forest[0]: Q(1)}
    out = defaultdict(Q)
    pairs = list(combinations(range(len(forest)), 2))
    for i, j in pairs:
        rest = [t for k, t in enumerate(forest) if k not in (i, j)]
        rest.append(join(forest[i], forest[j]))
        for tree, probability in ancestral_law(tuple(sorted(rest, key=repr))).items():
            out[tree] += probability / len(pairs)
    return dict(out)


def gene_law(shape, x, y):
    """X=e^(-b1), Y=e^(-b2); exact finite Kingman event construction."""
    if not (0 <= x <= 1 and 0 <= y <= 1):
        raise ValueError("X and Y must lie in [0,1]")
    law = defaultdict(Q)

    def add(forest, mass):
        for tree, probability in ancestral_law(tuple(sorted(forest, key=repr))).items():
            law[tree] += mass * probability

    if shape == "caterpillar":
        add([join(join(0, 1), 2), 3], (1 - x) * (1 - y))
        add([join(0, 1), 2, 3], (1 - x) * y)
        add([0, 1, 2, 3], x * y**3)
        for i, j in combinations(range(3), 2):
            other = 3 - i - j
            add([join(i, j), other, 3], x * (y - y**3) / 2)
            add([join(join(i, j), other), 3], x * (2 - 3 * y + y**3) / 6)
    elif shape == "balanced":
        for a, p in [([join(0, 1)], 1 - x), ([0, 1], x)]:
            for b, q in [([join(2, 3)], 1 - y), ([2, 3], y)]:
                add(a + b, p * q)
    else:
        raise ValueError("shape must be caterpillar or balanced")
    result = tuple(law[t] for t in TREES)
    assert sum(result) == 1 and min(result) >= 0
    return result


def profile_distance(profile, a):
    return tuple(sum(distances(i, a)[k] for i in profile) for k in range(6))


def accuracy(law, a, balanced=False, loci=2):
    """Sum unordered profiles with their exact multinomial multiplicities."""
    if loci < 1:
        raise ValueError("loci must be positive")
    total = Q(0)
    for profile in combinations_with_replacement(range(15), loci):
        multiplicity = factorial(loci) // prod(factorial(profile.count(i)) for i in set(profile))
        probability = multiplicity * prod(law[i] for i in profile)
        total += probability * target_mass(profile_distance(profile, a), balanced)
    return total


def mixture_accuracy(law, balanced=False, loci=2, low_weight=Q(1, 3)):
    return (low_weight * accuracy(law, Q(1, 4), balanced, loci)
            + (1 - low_weight) * accuracy(law, Q(3, 4), balanced, loci))


def mixture_output(first, second):
    """Exact output distribution for two observed trees, without MSC parameters.

    Trees are literal nested pairs, e.g. ``(((0, 1), 2), 3)``. Choose the node
    numbering once for the whole data set, then choose minimum cluster pairs
    uniformly at each UPGMA stage. This function integrates both random choices.
    """
    def normalize(t):
        return t if isinstance(t, int) else join(normalize(t[0]), normalize(t[1]))
    profile = tuple(TREES.index(normalize(t)) for t in (first, second))
    out = defaultdict(Q)
    for a, weight in ((Q(1, 4), Q(1, 3)), (Q(3, 4), Q(2, 3))):
        for tree, probability in upgma(profile_distance(profile, a)).items():
            out[tree] += weight * probability
    return dict(out)


def optimal_intervals(shape, x, y):
    """Complete two-locus optimum, including nonstrict endpoint numberings."""
    if not (0 < x < 1 and 0 < y < 1):
        raise ValueError("optimality classification assumes 0<X,Y<1")
    if shape == "caterpillar":
        sign = 36 + 18*y - 36*y*y - x*(36 + 9*y - 24*y*y - 2*y**5)
        return ["(2/3,1)"] if sign > 0 else ["(0,1/2)"] if sign < 0 else ["(0,1/2)", "(2/3,1)"]
    sign = 17*x*y - 18*x - 18*y + 18
    return ["(1/2,1)"] if sign > 0 else ["{0}"] if sign < 0 else ["{0}", "(1/2,1)"]


def main():
    import argparse
    import json
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--shape", choices=("caterpillar", "balanced"), default="caterpillar")
    parser.add_argument("--X", type=Q, default=Q(1, 2))
    parser.add_argument("--Y", type=Q, default=Q(1, 2))
    parser.add_argument("--loci", type=int, default=2)
    args = parser.parse_args()
    law = gene_law(args.shape, args.X, args.Y)
    standard = accuracy(law, Q(1, 2), args.shape == "balanced", args.loci)
    mixture = mixture_accuracy(law, args.shape == "balanced", args.loci)
    out = {"shape": args.shape, "X": str(args.X), "Y": str(args.Y), "loci": args.loci,
           "standard_accuracy": str(standard), "mixture_accuracy": str(mixture),
           "mixture_minus_standard": str(mixture - standard),
           "scope": "universal improvement applies only to two loci"}
    if args.loci == 2 and 0 < args.X < 1 and 0 < args.Y < 1:
        out["optimal_numbering_parameters"] = optimal_intervals(args.shape, args.X, args.Y)
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
