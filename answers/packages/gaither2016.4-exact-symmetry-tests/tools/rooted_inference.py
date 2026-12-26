#!/usr/bin/env python3
"""Rooted-triplet symmetry tests followed by the classical Aho BUILD algorithm.

Input: {"taxa": [names...], "loci": [[n-taxon site patterns...], ...]}.
Default: polynomial-time conservative energy certificates on whole loci.
Ambiguous triples or inconsistent constraints produce an explicit unresolved
result. The probability of returning a wrong tree is at most T*alpha under
the true-triplet swap nulls; this is an unconditional error bound.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
from itertools import combinations
import json
from math import comb
from pathlib import Path
import sys

from quartet_symmetry import analyze


def build_tree(taxa, triples):
    """Aho et al. (1981) BUILD, with explicit inconsistency detection."""
    taxa = tuple(sorted(taxa))
    if len(taxa) == 1:
        return taxa[0]
    if not taxa:
        raise ValueError("BUILD requires a nonempty taxon set")
    members = set(taxa)
    adjacency = {a: set() for a in taxa}
    relevant = [(a, b, c) for a, b, c in triples if {a, b, c} <= members]
    for a, b, _ in relevant:
        adjacency[a].add(b)
        adjacency[b].add(a)
    remaining = set(taxa)
    components = []
    while remaining:
        component = {min(remaining)}
        frontier = list(component)
        while frontier:
            a = frontier.pop()
            new = adjacency[a] - component
            component.update(new)
            frontier.extend(new)
        remaining.difference_update(component)
        components.append(component)
    if len(components) == 1:
        raise ValueError("rooted triple constraints are incompatible")
    return [build_tree(component, relevant) for component in components]


def newick(tree, names):
    if isinstance(tree, int):
        return "'" + str(names[tree]).replace("'", "''") + "'"
    return "(" + ",".join(newick(child, names) for child in tree) + ")"


def infer(data, alpha=None, method="certified", max_states=2_000_000):
    if not isinstance(data, dict):
        raise ValueError("input must be a JSON object")
    names = data.get("taxa")
    loci = data.get("loci")
    if not isinstance(names, list) or len(names) < 3 or len(set(map(str, names))) != len(names):
        raise ValueError("taxa must contain at least three distinct names")
    if not isinstance(loci, list) or any(not isinstance(locus, list) for locus in loci):
        raise ValueError("loci must be an array of locus arrays")
    if any(not isinstance(site, list) or len(site) != len(names) for locus in loci for site in locus):
        raise ValueError("each site must have one state per named taxon")
    queries = comb(len(names), 3)
    # ceil(log2(L+2)), computed exactly; slow vanishing improves practical power.
    level_divisor = (len(loci) + 1).bit_length()
    level = Fraction(1, 20 * queries * level_divisor) if alpha is None else Fraction(alpha)
    if not 0 < level < 1:
        raise ValueError("alpha must lie strictly between zero and one")
    triples, records, ambiguous = [], [], []
    for leaves in combinations(range(len(names)), 3):
        tests, survivors = [], []
        for pair in combinations(leaves, 2):
            other = next(x for x in leaves if x not in pair)
            # A fixed dummy coordinate embeds the three observed taxa into
            # the existing four-position pattern involution injectively.
            projected = [[[0, site[other], site[pair[0]], site[pair[1]]]
                          for site in locus] for locus in loci]
            result = analyze(projected, method=method, max_states=max_states)
            key = "certificate_p_value" if method == "certified" else "tail_probability"
            value = Fraction(result[key])
            tests.append({"cherry": [names[x] for x in pair], "outgroup": names[other],
                          "p_value": str(value), "rejected": value <= level,
                          "raw_count_statistic": result["raw_count_statistic"],
                          "coordinates": result["coordinates"]})
            if value > level:
                survivors.append((*pair, other))
        records.append({"taxa": [names[x] for x in leaves], "tests": tests,
                        "nonrejected_candidates": len(survivors)})
        if len(survivors) == 1:
            triples.append(survivors[0])
        else:
            ambiguous.append([names[x] for x in leaves])
    result = {"status": "unresolved", "method": method, "units": "whole_loci",
              "locus_count": len(loci), "triplet_count": queries, "alpha": str(level),
              "unconditional_wrong_tree_bound": str(min(Fraction(1), queries * level)),
              "default_vanishing_level": alpha is None,
              "default_level_divisor": level_divisor if alpha is None else None,
              "triplet_tests": records, "ambiguous_triplets": ambiguous,
              "tree": None, "newick": None}
    if ambiguous:
        result["reason"] = "Some triplets do not have exactly one nonrejected candidate."
        return result
    try:
        tree = build_tree(range(len(names)), triples)
    except ValueError as error:
        result["reason"] = str(error)
        return result
    result.update(status="resolved", tree=tree, newick=newick(tree, names) + ";",
                  reason="Every triplet has one nonrejected candidate and BUILD is compatible.")
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    parser.add_argument("--alpha", help="Per-test rational level; default vanishes with locus count")
    parser.add_argument("--method", choices=("certified", "exact"), default="certified")
    parser.add_argument("--max-states", type=int, default=2_000_000)
    args = parser.parse_args()
    print(json.dumps(infer(json.loads(args.input.read_text()), args.alpha, args.method,
                           args.max_states), indent=2))


if __name__ == "__main__":
    try:
        main()
    except (ValueError, RuntimeError, OSError, ZeroDivisionError) as error:
        print(f"error: {error}", file=sys.stderr)
        raise SystemExit(2)
