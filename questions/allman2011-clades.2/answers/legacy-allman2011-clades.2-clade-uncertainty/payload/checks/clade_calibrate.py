#!/usr/bin/env python3
"""Exact, fixed-invariant clade calibration from rooted gene trees.

Input is JSON with candidate, outside, a, b and trees. Each tree is a taxon
string or a nested list of at least two children. Branch lengths are not used.
The test assumes independent loci and the block-exchangeable null law described
in the paper. It is not automatically valid for arbitrary estimated trees.
"""
from __future__ import annotations

import argparse
from collections import Counter
from fractions import Fraction
import json
from pathlib import Path


def hierarchy(tree):
    if isinstance(tree, str):
        if not tree:
            raise ValueError("empty taxon label")
        leaf = frozenset([tree])
        return leaf, frozenset([leaf])
    if not isinstance(tree, list) or len(tree) < 2:
        raise ValueError("a tree node must be a label or a list of at least two children")
    taxa, clades = set(), set()
    for child in tree:
        leaves, family = hierarchy(child)
        if taxa.intersection(leaves):
            raise ValueError("a taxon occurs more than once in a tree")
        taxa.update(leaves)
        clades.update(family)
    root = frozenset(taxa)
    clades.add(root)
    return root, frozenset(clades)


def score(clades, candidate, outside, a, b):
    return sum((int(a in D) - int(b in D))
               for D in clades if D - candidate == outside)


def sign_counts(magnitudes):
    counts = {0: 1}
    for a in magnitudes:
        if a < 0:
            raise ValueError("magnitudes must be nonnegative")
        new = Counter()
        for s, count in counts.items():
            new[s + a] += count
            new[s - a] += count
        counts = dict(new)
    return counts


def fraction_json(value):
    return {"numerator": value.numerator, "denominator": value.denominator}


def calibrate(data):
    candidate = frozenset(data["candidate"])
    outside = frozenset(data["outside"])
    a, b = data["a"], data["b"]
    if a == b or a not in candidate or b not in candidate:
        raise ValueError("a and b must be distinct members of candidate")
    if not outside or candidate.intersection(outside):
        raise ValueError("outside must be nonempty and disjoint from candidate")
    trees = data["trees"]
    if not trees:
        raise ValueError("at least one independent locus is required")
    scores, all_taxa = [], None
    for tree in trees:
        taxa, clades = hierarchy(tree)
        if all_taxa is None:
            all_taxa = taxa
        if taxa != all_taxa or not candidate.union(outside) <= taxa:
            raise ValueError("all trees must have the same taxa and include the specified sets")
        scores.append(score(clades, candidate, outside, a, b))
    counts = sign_counts([abs(z) for z in scores])
    observed = abs(sum(scores))
    numerator = sum(count for total, count in counts.items() if abs(total) >= observed)
    pvalue = Fraction(numerator, 2 ** len(scores))
    variance = Fraction(sum(z*z for z in scores), len(scores)**2)
    return {
        "loci": len(scores), "nonzero_loci": sum(z != 0 for z in scores),
        "scores": scores, "invariant_mean": fraction_json(Fraction(sum(scores), len(scores))),
        "conditional_null_variance_of_mean": fraction_json(variance),
        "two_sided_exact_pvalue": fraction_json(pvalue),
        "interpretation": "Small p-values reject the prespecified clade-invariant null; a large p-value does not establish a clade.",
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    args = parser.parse_args()
    print(json.dumps(calibrate(json.loads(args.input.read_text())), indent=2))


if __name__ == "__main__":
    main()
