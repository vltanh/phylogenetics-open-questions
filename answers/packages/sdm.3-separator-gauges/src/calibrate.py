#!/usr/bin/env python3
"""Exact calibration for the hub/core/shared-pair coverage family.

This is a reference algorithm for the theorem's exact proportional model, not
a replacement for noisy-data SDM. Input and output use JSON; rational values
may be integers or fraction strings. No third-party dependency is required.
"""
from __future__ import annotations

from fractions import Fraction
from itertools import combinations
import argparse
import json
from pathlib import Path


def matrix(record):
    taxa = record["taxa"]
    if len(set(taxa)) != len(taxa):
        raise ValueError("A source repeats a taxon name")
    rows = record["distances"]
    if len(rows) != len(taxa) or any(len(row) != len(taxa) for row in rows):
        raise ValueError("Distance matrix is not square")
    d = {(a, b): Fraction(str(rows[i][j]))
         for i, a in enumerate(taxa) for j, b in enumerate(taxa)}
    for a in taxa:
        if d[a, a]:
            raise ValueError("Nonzero source diagonal")
        for b in taxa:
            if d[a, b] != d[b, a] or (a != b and d[a, b] <= 0):
                raise ValueError("Sources must be symmetric with positive off-diagonal entries")
    return taxa, d


def quartet_contrast(d, core):
    a, b, c, e = core
    return d[a, b] + d[c, e] - d[a, c] - d[b, e]


def calibrate(data):
    satellites = data["satellites"]
    if len(satellites) != 2 or len(set(satellites)) != 2:
        raise ValueError("Exactly two distinct satellite taxa are required")
    hub_taxa, hub = matrix(data["hub"])
    spokes = data["spokes"]
    if len(spokes) < 2:
        raise ValueError("At least two spokes are required")
    cores = [s["core"] for s in spokes]
    core_taxa = [x for c in cores for x in c]
    if any(len(c) != 4 for c in cores) or len(set(core_taxa)) != len(core_taxa):
        raise ValueError("The cores must be disjoint four-taxon sets")
    if set(core_taxa) != set(hub_taxa) or set(core_taxa) & set(satellites):
        raise ValueError("Hub must contain exactly the disjoint cores")

    sources = [hub]
    source_taxa = [hub_taxa]
    ratios = []
    for record, core in zip(spokes, cores):
        taxa, d = matrix(record)
        if set(taxa) != set(core + satellites):
            raise ValueError("Each spoke must contain its core and the two satellites")
        a, b = quartet_contrast(hub, core), quartet_contrast(d, core)
        if not a or not b or a / b <= 0:
            raise ValueError("A core has zero or incompatibly signed quartet contrast")
        ratios.append(a / b)
        sources.append(d)
        source_taxa.append(taxa)

    r = len(spokes)
    hub_factor = Fraction(r + 1) / (1 + sum(ratios))
    factors = [hub_factor] + [hub_factor * ratio for ratio in ratios]
    combined = {}
    for taxa, d, factor in zip(source_taxa, sources, factors):
        for a, b in combinations(taxa, 2):
            key = tuple(sorted((a, b)))
            value = factor * d[a, b]
            if key in combined and combined[key] != value:
                raise ValueError("Inputs fail exact proportional overlap compatibility; use a noisy-data method")
            combined[key] = value

    taxa = hub_taxa + satellites
    expected = len(taxa) * (len(taxa) - 1) // 2
    if len(combined) != expected:
        raise ValueError("Coverage did not yield a complete output")
    rows = [[str(0 if a == b else combined[tuple(sorted((a, b)))])
             for b in taxa] for a in taxa]
    return {
        "taxa": taxa,
        "distances": rows,
        "rate_factors": [str(v) for v in factors],
        "offsets": "all zero after satellite-balance anchoring",
        "unanchored_free_coordinates": r - 1,
        "anchor_spokes": list(range(1, r)),
        "exact_overlap_compatibility": True,
        "scope": "Exact hub-and-spokes calibration; no noisy-data accuracy claim",
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    result = json.dumps(calibrate(json.loads(args.input.read_text())), indent=2) + "\n"
    if args.output:
        args.output.write_text(result)
    else:
        print(result, end="")


if __name__ == "__main__":
    main()
