#!/usr/bin/env python3
"""Exact scorer for a supplied fixed-weight displayed-tree/switching table.

Input JSON: {"states": 2, "sites": [[{"tree":"T1", "weight":"1/2",
"parsimony":1}, ...], ...]}. Duplicate tree identifiers are aggregated before
maximization and must have identical parsimony scores within a site.
This program does not enumerate a network's displayed trees or estimate weights.
"""

import argparse
import json
from fractions import Fraction
from pathlib import Path


def score_table(data):
    r = data["states"]
    if isinstance(r, bool) or not isinstance(r, int) or r < 2:
        raise ValueError("states must be an integer at least two")
    total = Fraction(1)
    sites = []
    for site in data["sites"]:
        if not site:
            raise ValueError("every site needs a nonempty table")
        trees = {}
        for entry in site:
            t, p = entry["tree"], entry["parsimony"]
            if not isinstance(t, str):
                raise ValueError("tree identifiers must be strings")
            if isinstance(p, bool) or not isinstance(p, int) or p < 0:
                raise ValueError("parsimony must be a nonnegative integer")
            raw_w = entry["weight"]
            if isinstance(raw_w, float) or isinstance(raw_w, bool):
                raise ValueError("weights must be exact integers or fraction/decimal strings")
            w = Fraction(raw_w)
            if w < 0:
                raise ValueError("weights cannot be negative")
            if t in trees and trees[t][1] != p:
                raise ValueError("one tree has inconsistent parsimony scores within a site")
            old = trees.get(t, (Fraction(0), p))
            trees[t] = (old[0] + w, p)
        if sum(w for w, _ in trees.values()) != 1:
            raise ValueError("weights must sum to one separately at every site")
        values = {t: w / (r ** (p + 1)) for t, (w, p) in trees.items() if w > 0}
        best = max(values.values())
        total *= best
        sites.append({
            "profile_likelihood": str(best),
            "maximizers": sorted(t for t, value in values.items() if value == best),
            "ordinary_soft_parsimony": min(p for _, p in trees.values()),
            "aggregated_weights": {t: str(w) for t, (w, _) in sorted(trees.items())},
        })
    return {"profile_likelihood": str(total), "sites": sites}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    args = parser.parse_args()
    print(json.dumps(score_table(json.loads(args.input.read_text())), indent=2))


if __name__ == "__main__":
    main()
