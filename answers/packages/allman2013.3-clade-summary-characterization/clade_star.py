#!/usr/bin/env python3
"""Exact clade-summary STAR and its sharp depth-profile augmentation.

Only Python's standard library is used. Numbers are rational throughout.
Tree inputs must be rooted, binary, and contain each taxon exactly once.
Newick branch lengths are accepted and ignored, as required by STAR.
"""

from __future__ import annotations

import argparse
from collections import Counter
from fractions import Fraction
from itertools import combinations
import json
from pathlib import Path
import re
import sys


def parse_newick(text):
    tokens = re.findall(r"\(|\)|,|:|;|'(?:[^']|'')*'|[^\s(),:;]+", text)
    position = 0

    def read():
        nonlocal position
        if position >= len(tokens):
            raise ValueError("Unexpected end of Newick input")
        if tokens[position] == "(":
            position += 1
            left = read()
            if position >= len(tokens) or tokens[position] != ",":
                raise ValueError("Every internal node must have exactly two children")
            position += 1
            right = read()
            if position >= len(tokens) or tokens[position] != ")":
                raise ValueError("Every internal node must have exactly two children")
            position += 1
            tree = (left, right)
            if position < len(tokens) and tokens[position] not in (":", ",", ")", ";"):
                position += 1  # Internal support/name; not used by STAR.
        else:
            label = tokens[position]
            if label in (",", ")", ":", ";"):
                raise ValueError("Expected a taxon label")
            tree = label[1:-1].replace("''", "'") if label.startswith("'") else label
            position += 1
        if position < len(tokens) and tokens[position] == ":":
            position += 2  # Ignore a supplied branch length.
            if position > len(tokens):
                raise ValueError("Missing branch length after ':'")
        return tree

    trees = []
    while position < len(tokens):
        tree = read()
        if position >= len(tokens) or tokens[position] != ";":
            raise ValueError("Each Newick tree must end in ';'")
        position += 1
        trees.append(tree)
    if not trees:
        raise ValueError("No gene trees supplied")
    return trees


def newick(tree):
    if isinstance(tree, str):
        return "'" + tree.replace("'", "''") + "'"
    return "(" + newick(tree[0]) + "," + newick(tree[1]) + ")"


def inspect_tree(tree):
    """Return the literal leaf list, clade sets, and every MRCA depth."""
    clades = []
    depths = {}

    def visit(node, depth):
        if isinstance(node, str):
            return [node]
        left = visit(node[0], depth + 1)
        right = visit(node[1], depth + 1)
        for a in left:
            for b in right:
                pair = tuple(sorted((a, b)))
                if a == b or pair in depths:
                    raise ValueError("Each taxon must appear exactly once in a gene tree")
                depths[pair] = depth
        leaves = left + right
        clades.append(frozenset(leaves))
        return leaves

    leaves = visit(tree, 0)
    if len(leaves) != len(set(leaves)):
        raise ValueError("Repeated taxon in a gene tree")
    return leaves, clades, depths


def summarize(trees, include_hinges=False, weights=None):
    if not trees:
        raise ValueError("At least one tree is required")
    taxa = sorted(inspect_tree(trees[0])[0])
    n = len(taxa)
    if n < 2:
        raise ValueError("At least two taxa are required")
    if weights is None:
        weights = [Fraction(1)] * len(trees)
    weights = [Fraction(w) for w in weights]
    if len(weights) != len(trees) or any(w < 0 for w in weights) or sum(weights) <= 0:
        raise ValueError("Weights must be nonnegative, have positive sum, and match the loci")
    normalizer = sum(weights)
    counts = Counter()
    histograms = ({p: [Fraction(0)] * (n - 1) for p in combinations(taxa, 2)}
                  if include_hinges else {})
    for tree, weight in zip(trees, weights):
        leaves, clades, depths = inspect_tree(tree)
        if sorted(leaves) != taxa:
            raise ValueError("All gene trees must have the same complete taxon set")
        for clade in clades:
            if 1 < len(clade) < n:
                counts[clade] += weight
        if include_hinges:
            for pair, depth in depths.items():
                histograms[pair][depth] += weight
    answer = {
        "format": "clade-star-summary-v1",
        "taxa": taxa,
        "loci": len(trees),
        "clades": [
            {"taxa": sorted(c), "probability": str(w / normalizer)}
            for c, w in sorted(counts.items(), key=lambda item: tuple(sorted(item[0])))
        ],
    }
    if include_hinges:
        records = []
        for pair, histogram in histograms.items():
            values = [Fraction(0)] * max(0, n - 3)
            tail_probability = Fraction(0)
            excess = Fraction(0)
            for d in reversed(range(n - 3)):
                tail_probability += histogram[d + 2] / normalizer
                excess += tail_probability
                values[d] = excess
            records.append({"pair": list(pair), "values": list(map(str, values))})
        answer["hinge_moments"] = records
    return answer


def distance_matrix(summary, numbering=None):
    taxa = summary["taxa"]
    if len(taxa) != len(set(taxa)) or len(taxa) < 2:
        raise ValueError("Summary taxa must be distinct and contain at least two labels")
    n = len(taxa)
    a = [Fraction(n - d) for d in range(n - 1)] if numbering is None else list(map(Fraction, numbering))
    if len(a) != n - 1:
        raise ValueError("A numbering must contain exactly n-1 entries, at depths 0 through n-2")
    slope = a[1] - a[0] if n >= 3 else Fraction(0)
    curvature = [a[d] - 2 * a[d + 1] + a[d + 2] for d in range(n - 3)]
    needed = [d for d, value in enumerate(curvature) if value]
    positions = {x: i for i, x in enumerate(taxa)}
    shared = {tuple(sorted(p)): Fraction(0) for p in combinations(taxa, 2)}
    seen = set()
    for record in summary["clades"]:
        c = frozenset(record["taxa"])
        p = Fraction(record["probability"])
        if c in seen or len(c) != len(record["taxa"]) or not c <= set(taxa):
            raise ValueError("Invalid, repeated, or unknown clade")
        if not 1 < len(c) < n or not 0 <= p <= 1:
            raise ValueError("Supply proper non-singleton clades with probabilities in [0,1]")
        seen.add(c)
        for pair in combinations(sorted(c), 2):
            shared[pair] += p
    hinges = {}
    for record in summary.get("hinge_moments", []):
        pair = tuple(sorted(record["pair"]))
        if pair in hinges or len(pair) != 2 or pair not in shared:
            raise ValueError("Invalid or repeated hinge pair")
        values = list(map(Fraction, record["values"]))
        if len(values) != max(0, n - 3) or any(v < 0 for v in values):
            raise ValueError("Each pair needs n-3 nonnegative hinge moments")
        hinges[pair] = values
    if needed and any(pair not in hinges for pair in shared):
        raise ValueError(
            "This non-affine numbering is not recoverable from clade marginals alone. "
            f"It needs hinge coordinates {needed}; summarize with --hinges, or run "
            f"'witness --taxa {n} --depth {needed[0]}' for an exact counterexample."
        )
    matrix = [[Fraction(0) for _ in taxa] for _ in taxa]
    for pair, z in shared.items():
        value = a[0] + slope * z
        if needed:
            value += sum(curvature[d] * hinges[pair][d] for d in needed)
        i, j = (positions[x] for x in pair)
        matrix[i][j] = matrix[j][i] = 2 * value
    return matrix


def upgma(taxa, matrix):
    """Average linkage with deterministic label-based tie breaking; topology only."""
    clusters = {i: (tuple([taxa[i]]), 1, taxa[i]) for i in range(len(taxa))}
    distances = {(i, j): matrix[i][j] for i, j in combinations(range(len(taxa)), 2)}
    next_id = len(taxa)
    while len(clusters) > 1:
        i, j = min(distances, key=lambda p: (distances[p], clusters[p[0]][0], clusters[p[1]][0]))
        ni, nj = clusters[i][1], clusters[j][1]
        updated = {}
        for k in clusters:
            if k not in (i, j):
                updated[(k, next_id)] = (
                    ni * distances[tuple(sorted((i, k)))] + nj * distances[tuple(sorted((j, k)))]
                ) / (ni + nj)
        left, right = sorted((clusters[i], clusters[j]), key=lambda c: c[0])
        merged = (tuple(sorted(left[0] + right[0])), ni + nj, (left[2], right[2]))
        distances = {p: d for p, d in distances.items() if i not in p and j not in p}
        distances.update(updated)
        del clusters[i], clusters[j]
        clusters[next_id] = merged
        next_id += 1
    return newick(next(iter(clusters.values()))[2]) + ";"


def witness(n, d):
    if d < 0 or d + 4 > n:
        raise ValueError("A witness depth must satisfy 0 <= depth <= n-4")
    r = n - d - 4
    A, B, C = "0", "1", "2"
    D = "3"
    for x in range(4, r + 4):
        D = (D, str(x))
    positive = [(((A, B), C), D), ((A, C), (B, D)), (A, ((C, D), B))]
    negative = [(((A, C), B), D), (A, ((B, D), C)), ((A, B), (C, D))]
    for x in range(r + 4, n):
        positive = [(str(x), t) for t in positive]
        negative = [(str(x), t) for t in negative]
    return positive, negative


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    summarize_parser = commands.add_parser("summarize")
    summarize_parser.add_argument("--trees", type=Path, required=True)
    summarize_parser.add_argument("--hinges", action="store_true")
    summarize_parser.add_argument("--weights", type=Path, help="JSON list of nonnegative rational locus weights")
    infer_parser = commands.add_parser("infer")
    infer_parser.add_argument("--summary", type=Path, required=True)
    infer_parser.add_argument("--numbering", help="Comma-separated node numbers; default n,n-1,...,2")
    witness_parser = commands.add_parser("witness")
    witness_parser.add_argument("--taxa", type=int, required=True)
    witness_parser.add_argument("--depth", type=int, required=True)
    args = parser.parse_args()
    try:
        if args.command == "summarize":
            trees = parse_newick(args.trees.read_text())
            weights = json.loads(args.weights.read_text()) if args.weights else None
            result = summarize(trees, args.hinges, weights)
        elif args.command == "infer":
            summary = json.loads(args.summary.read_text())
            numbering = args.numbering.split(",") if args.numbering else None
            matrix = distance_matrix(summary, numbering)
            result = {"taxa": summary["taxa"], "distance_matrix": [list(map(str, row)) for row in matrix],
                      "upgma_topology": upgma(summary["taxa"], matrix)}
        else:
            positive, negative = witness(args.taxa, args.depth)
            result = {"positive": [newick(t) + ";" for t in positive],
                      "negative": [newick(t) + ";" for t in negative],
                      "positive_summary": summarize(positive, True),
                      "negative_summary": summarize(negative, True),
                      "focal_pair": ["0", "1"],
                      "star_gap": f"(2/3)*(a[{args.depth}]-2*a[{args.depth+1}]+a[{args.depth+2}])"}
        print(json.dumps(result, indent=2))
    except (ValueError, KeyError, TypeError, OSError) as error:
        parser.error(str(error))


if __name__ == "__main__":
    main()
