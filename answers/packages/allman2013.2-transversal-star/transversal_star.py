#!/usr/bin/env python3
"""Exact transversal STAR distances in O(M n^2) arithmetic operations per locus.

Input: rooted binary gene trees, one Newick tree per nonempty line, and a JSON
mapping from individual labels to species. Every locus must represent every
species. Branch lengths and internal labels are ignored. Only the Python
standard library is used. --float trades exact fractions for floating point.

Example:
    python3 transversal_star.py genes.nwk species.json --tree

The library function supports fixed nonnegative individual sampling weights.
These weights must be chosen independently of the observed genealogy if the
MSC expectation-invariance interpretation is desired.
"""

from __future__ import annotations

import argparse
import itertools
import json
import re
import sys
from collections import Counter
from fractions import Fraction


def leaves(tree):
    result = []
    stack = [tree]
    while stack:
        node = stack.pop()
        if isinstance(node, str):
            result.append(node)
        else:
            stack.append(node[1])
            stack.append(node[0])
    return result


def parse_newick(text):
    """Read a rooted binary Newick tree, including quoted individual labels."""
    tokens = re.findall(r"'(?:[^']|'')*'|[^\s(),:;]+|[(),:;]", text)
    pos = 0

    def suffix():
        nonlocal pos
        if pos < len(tokens) and tokens[pos] == ":":
            pos += 1
            if pos == len(tokens) or tokens[pos] in "(),:;":
                raise ValueError("Missing branch length after ':'")
            float(tokens[pos])
            pos += 1

    def subtree():
        nonlocal pos
        if pos == len(tokens):
            raise ValueError("Unexpected end of Newick")
        if tokens[pos] == "(":
            pos += 1
            left = subtree()
            if pos == len(tokens) or tokens[pos] != ",":
                raise ValueError("A rooted binary node must have two children")
            pos += 1
            right = subtree()
            if pos == len(tokens) or tokens[pos] != ")":
                raise ValueError("Only rooted binary Newick input is supported")
            pos += 1
            if pos < len(tokens) and tokens[pos] not in {",", ")", ":", ";"}:
                pos += 1  # Ignore an internal label or support value.
            suffix()
            return (left, right)
        label = tokens[pos]
        if label in {",", ")", ":", ";"}:
            raise ValueError(f"Unexpected token {label!r}")
        pos += 1
        suffix()
        if label.startswith("'"):
            label = label[1:-1].replace("''", "'")
        return label

    tree = subtree()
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


def transversal_star(tree, species_of, species=None, sample_weights=None, exact=True):
    """Return (species_order, distance_matrix) for one fully covered locus.

    Tree is a leaf string or a pair of trees. Mapping species_of assigns each
    individual to a species. Uniform within-species choice is the default.
    Optional weights are normalized within each species, not across species.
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
    weights = {a: number(1 if sample_weights is None else sample_weights[a]) for a in labels}
    if any(w < 0 for w in weights.values()):
        raise ValueError("Individual sampling weights must be nonnegative")
    totals = [zero for _ in species]
    for a in labels:
        totals[index[species_of[a]]] += weights[a]
    if any(t == 0 for t in totals):
        raise ValueError("Every species needs positive total sampling weight")
    leafmass = {a: weights[a] / totals[index[species_of[a]]] for a in labels}
    depth = [[zero for _ in species] for _ in species]

    def visit(node):
        if isinstance(node, str):
            v = [zero for _ in species]
            v[index[species_of[node]]] = leafmass[node]
            return v
        if len(node) != 2:
            raise ValueError("Only binary rooted trees are supported")
        left, right = visit(node[0]), visit(node[1])
        avoid_right = products_excluding_pairs([one - p for p in right], one)
        avoid_left = products_excluding_pairs([one - p for p in left], one)
        for i in range(n):
            for j in range(i + 1, n):
                term = left[i] * left[j] * (one - avoid_right[i][j])
                term += right[i] * right[j] * (one - avoid_left[i][j])
                depth[i][j] += term
                depth[j][i] += term
        return [left[i] + right[i] for i in range(n)]

    visit(tree)
    distances = [[zero if i == j else 2 * (n - depth[i][j])
                  for j in range(n)] for i in range(n)]
    return species, distances


def average_loci(trees, species_of, locus_weights=None, exact=True):
    """Average locus matrices with deterministic nonnegative locus weights."""
    trees = list(trees)
    if not trees:
        raise ValueError("At least one gene tree is required")
    species = sorted({species_of[a] for a in leaves(trees[0])})
    number = Fraction if exact else float
    weights = ([number(1) for _ in trees] if locus_weights is None
               else [number(w) for w in locus_weights])
    if len(weights) != len(trees) or any(w < 0 for w in weights) or sum(weights) <= 0:
        raise ValueError("Supply one nonnegative locus weight per tree, with positive total")
    weight_sum = sum(weights)
    n = len(species)
    result = [[number(0) for _ in species] for _ in species]
    for tree, weight in zip(trees, weights):
        _, matrix = transversal_star(tree, species_of, species=species, exact=exact)
        for i in range(n):
            for j in range(n):
                result[i][j] += weight * matrix[i][j] / weight_sum
    return species, result


def upgma(species, distances):
    """A deterministic rooted topology; ties use the species ordering.

    This conventional O(n^3) assembly is separate from the O(M n^2) locus step.
    Edge lengths are omitted: STAR distances are not coalescent-unit lengths.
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
            weights = json.load(handle)
    names, matrix = average_loci(trees, mapping, weights, exact=not args.float)
    print("species\t" + "\t".join(names))
    for name, row in zip(names, matrix):
        print(name + "\t" + "\t".join(str(x) for x in row))
    if args.tree:
        print(upgma(names, matrix), file=sys.stderr)


if __name__ == "__main__":
    main()
