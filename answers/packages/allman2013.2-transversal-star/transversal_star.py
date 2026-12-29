#!/usr/bin/env python3
"""Exact transversal STAR distances in O(M n^2) arithmetic operations per locus.

Supply rooted binary gene trees, one Newick tree per nonempty line, and a JSON
mapping from individual labels to species. Every locus must represent every
species. Branch lengths and internal labels are ignored. Only the Python
standard library is used. --float trades exact fractions for floating point.

    python3 transversal_star.py genes.nwk species.json --tree

The library function supports fixed nonnegative individual sampling weights.
These weights must be chosen independently of the observed genealogy if the
MSC expectation-invariance interpretation is desired.
"""

from __future__ import annotations

import argparse
import itertools
import json
import math
import random
import re
import sys
from fractions import Fraction


def leaves(tree):
    result = []
    stack = [tree]
    while stack:
        node = stack.pop()
        if isinstance(node, str):
            result.append(node)
        else:
            if len(node) != 2:
                raise ValueError("Each internal vertex must have two children")
            stack.append(node[1])
            stack.append(node[0])
    return result


def parse_newick(text):
    """Read a rooted binary tree iteratively, including Newick-quoted labels."""
    tokens = re.findall(r"'(?:[^']|'')*'|[^\s'(),:;]+|[(),:;]|'", text)
    pos = 0

    def label():
        nonlocal pos
        if pos == len(tokens) or tokens[pos] in {"(", ")", ",", ":", ";", "'"}:
            raise ValueError("Expected a leaf or node label")
        value = tokens[pos]
        pos += 1
        return value[1:-1].replace("''", "'") if value.startswith("'") else value

    def suffix():
        nonlocal pos
        if pos < len(tokens) and tokens[pos] == ":":
            pos += 1
            if pos == len(tokens) or not math.isfinite(float(tokens[pos])):
                raise ValueError("Expected a finite branch length")
            pos += 1

    stack = []
    while True:
        while pos < len(tokens) and tokens[pos] == "(":
            stack.append(None)
            pos += 1
        tree = label()
        suffix()
        while stack and stack[-1] is not None:
            if pos == len(tokens) or tokens[pos] != ")":
                raise ValueError("A rooted binary node must have exactly two children")
            pos += 1
            tree = (stack.pop(), tree)
            if pos < len(tokens) and tokens[pos] not in {",", ")", ":", ";"}:
                label()
            suffix()
        if not stack:
            break
        if pos == len(tokens) or tokens[pos] != ",":
            raise ValueError("Expected a second child")
        pos += 1
        stack[-1] = tree

    if pos < len(tokens) and tokens[pos] == ";":
        pos += 1
    if pos != len(tokens):
        raise ValueError("Trailing content after Newick tree")
    return tree


def products_excluding_pairs(factors, one):
    """All products excluding two distinct coordinates, with zero-safe division.

    Denominators below are explicitly nonzero. This uses O(n^2) arithmetic
    operations and handles any number of zero factors, including n=2.
    """
    n = len(factors)
    zeros = sum(x == 0 for x in factors)
    product = one
    for x in factors:
        if x != 0:
            product *= x
    out = [[one for _ in range(n)] for _ in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            if zeros > (factors[i] == 0) + (factors[j] == 0):
                value = one * 0
            else:
                value = product
                if factors[i] != 0:
                    value /= factors[i]
                if factors[j] != 0:
                    value /= factors[j]
            out[i][j] = out[j][i] = value
    return out


def individual_weights(labels, sample_weights):
    if sample_weights is None:
        return {a: Fraction(1) for a in labels}
    missing = set(labels) - set(sample_weights)
    if missing:
        raise ValueError(f"Missing weights for individuals {sorted(missing)}")
    raw = {a: Fraction(sample_weights[a]) for a in labels}
    if any(w < 0 for w in raw.values()):
        raise ValueError("Individual sampling weights must be nonnegative")
    return raw


def random_selector(tree, species_of, sample_weights, rng):
    """Draw one representative per species with exact rational probabilities."""
    labels = leaves(tree)
    raw = individual_weights(labels, sample_weights)
    groups = {}
    for a in labels:
        groups.setdefault(species_of[a], []).append(a)
    chosen = dict.fromkeys(labels, 0)
    for group in groups.values():
        scale = math.lcm(*(raw[a].denominator for a in group))
        masses = [int(raw[a] * scale) for a in group]
        total = sum(masses)
        if total == 0:
            raise ValueError("Every species needs positive total sampling weight")
        draw = rng.randrange(total)
        for a, mass in zip(group, masses):
            draw -= mass
            if draw < 0:
                chosen[a] = 1
                break
    return chosen


def transversal_star(tree, species_of, species=None, sample_weights=None, exact=True):
    """Return (species_order, distance_matrix) for one fully covered locus.

    Tree is a leaf string or a pair of trees. Mapping species_of assigns each
    individual to a species. Uniform within-species choice is the default.
    Optional weights are normalized within each species.
    """
    labels = leaves(tree)
    if len(set(labels)) != len(labels):
        raise ValueError("Individual labels must be unique within a gene tree")
    missing = set(labels) - set(species_of)
    if missing:
        raise ValueError(f"Unmapped individual labels: {sorted(missing)}")
    if species is None:
        species = sorted({species_of[a] for a in labels})
    else:
        species = list(species)
    if len(set(species)) != len(species):
        raise ValueError("Repeated species in the species order")
    represented = {species_of[a] for a in labels}
    if represented != set(species):
        raise ValueError("Each locus must represent exactly the common species set")
    number = Fraction if exact else float
    zero, one = number(0), number(1)
    n = len(species)
    if n < 2:
        raise ValueError("At least two species are required")
    index = {s: i for i, s in enumerate(species)}
    weights = individual_weights(labels, sample_weights)
    totals = [Fraction(0)] * n
    for a in labels:
        totals[index[species_of[a]]] += weights[a]
    if any(t == 0 for t in totals):
        raise ValueError("Every species needs positive total sampling weight")
    leafmass = {a: number(weights[a] / totals[index[species_of[a]]]) for a in labels}
    depth = [[zero for _ in species] for _ in species]

    work = [(tree, False)]
    values = []
    while work:
        node, ready = work.pop()
        if isinstance(node, str):
            v = [zero] * n
            v[index[species_of[node]]] = leafmass[node]
            values.append(v)
            continue
        if not ready:
            work.extend([(node, True), (node[1], False), (node[0], False)])
            continue
        right, left = values.pop(), values.pop()
        avoid_right = products_excluding_pairs([one - p for p in right], one)
        avoid_left = products_excluding_pairs([one - p for p in left], one)
        for i in range(n):
            for j in range(i + 1, n):
                term = left[i] * left[j] * (one - avoid_right[i][j])
                term += right[i] * right[j] * (one - avoid_left[i][j])
                depth[i][j] += term
                depth[j][i] += term
        values.append([min(one, left[i] + right[i]) for i in range(n)])
    distances = [[zero if i == j else 2 * (n - depth[i][j])
                  for j in range(n)] for i in range(n)]
    return species, distances


def average_loci(trees, species_of, locus_weights=None, exact=True,
                 sample_weights=None, rng=None):
    """Combine loci with deterministic weights and optional representative draws."""
    trees = list(trees)
    if not trees:
        raise ValueError("At least one gene tree is required")
    species = sorted(set(species_of.values()))
    number = Fraction if exact else float
    weights = ([Fraction(1)] * len(trees) if locus_weights is None
               else [Fraction(w) for w in locus_weights])
    if len(weights) != len(trees) or any(w < 0 for w in weights) or sum(weights) <= 0:
        raise ValueError("Supply one nonnegative locus weight per tree, with positive total")
    weight_sum = sum(weights)
    n = len(species)
    result = [[number(0) for _ in species] for _ in species]
    for tree, weight in zip(trees, weights):
        missing = set(leaves(tree)) - set(species_of)
        if missing:
            raise ValueError(f"Unmapped individuals {sorted(missing)}")
        sampling = sample_weights
        if rng is not None:
            sampling = random_selector(tree, species_of, sample_weights, rng)
        _, matrix = transversal_star(tree, species_of, species=species, exact=exact,
                                     sample_weights=sampling)
        share = number(weight / weight_sum)
        for i in range(n):
            for j in range(n):
                result[i][j] += share * matrix[i][j]
    return species, result


def upgma(species, distances):
    """A deterministic rooted topology with ties resolved by species ordering.

    This conventional O(n^3) assembly is separate from the O(M n^2) locus step.
    The output gives only the topology.
    """
    def quote(label):
        return "'" + str(label).replace("'", "''") + "'"

    active = {i: (i,) for i in range(len(species))}
    newick = {i: quote(s) for i, s in enumerate(species)}
    distance = {tuple(sorted((i, j))): distances[i][j]
                for i in active for j in active if i < j}
    next_id = len(species)
    while len(active) > 1:
        a, b = min(itertools.combinations(active, 2),
                   key=lambda ij: (distance[tuple(sorted(ij))], active[ij[0]], active[ij[1]]))
        size_a, size_b = len(active[a]), len(active[b])
        for c in active:
            if c not in (a, b):
                distance[tuple(sorted((next_id, c)))] = (
                    size_a * distance[tuple(sorted((a, c)))] +
                    size_b * distance[tuple(sorted((b, c)))]) / (size_a + size_b)
        active[next_id] = tuple(sorted(active[a] + active[b]))
        newick[next_id] = f"({newick[a]},{newick[b]})"
        del active[a], active[b]
        next_id += 1
    return newick[next(iter(active))] + ";"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("gene_trees", help="one rooted binary Newick tree per line")
    parser.add_argument("species_map", help="JSON map from individual labels to species")
    parser.add_argument("--weights", help="JSON list of deterministic locus weights")
    parser.add_argument("--individual-weights", help="JSON map from individuals to fixed weights")
    parser.add_argument("--sample", action="store_true", help="draw one representative per species")
    parser.add_argument("--seed", type=int, help="random seed for --sample")
    parser.add_argument("--float", action="store_true", help="use floating point instead of exact fractions")
    parser.add_argument("--tree", action="store_true", help="write an UPGMA topology to stderr")
    args = parser.parse_args()
    with open(args.species_map, encoding="utf-8") as handle:
        mapping = json.load(handle)
    with open(args.gene_trees, encoding="utf-8") as handle:
        trees = [parse_newick(line.strip()) for line in handle if line.strip()]
    weights = None
    if args.weights:
        with open(args.weights, encoding="utf-8") as handle:
            weights = json.load(handle, parse_float=Fraction)
    samples = None
    if args.individual_weights:
        with open(args.individual_weights, encoding="utf-8") as handle:
            samples = json.load(handle, parse_float=Fraction)
    if args.seed is not None and not args.sample:
        parser.error("--seed requires --sample")
    names, matrix = average_loci(
        trees, mapping, weights, exact=not args.float, sample_weights=samples,
        rng=random.Random(args.seed) if args.sample else None,
    )
    print("species\t" + "\t".join(names))
    for name, row in zip(names, matrix):
        print(name + "\t" + "\t".join(str(x) for x in row))
    if args.tree:
        print(upgma(names, matrix), file=sys.stderr)


if __name__ == "__main__":
    main()
