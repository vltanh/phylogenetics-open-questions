#!/usr/bin/env python3
"""Score complete six-taxon gene trees with a simultaneous error certificate."""
from __future__ import annotations

import argparse
from fractions import Fraction
from itertools import combinations
import json
from pathlib import Path

from infer_root import ROOTS, TOPOLOGIES

TAXA = frozenset("abcdef")
LOSSES = ({"ab", "acd", "aef"}, {"cd", "abc", "abd"}, {"ef", "abe", "abf"})
ACROSS = ({"ce", "cf", "de", "df"}, {"ae", "af", "be", "bf"}, {"ac", "ad", "bc", "bd"})


def canonical(side: str) -> str:
    if not isinstance(side, str) or len(set(side)) != len(side):
        raise ValueError("Each split side must list distinct taxa")
    group = frozenset(side)
    if not group <= TAXA or not 2 <= len(group) <= 4:
        raise ValueError("Only nontrivial splits of abcdef are supported")
    return "".join(min(sorted(group), sorted(TAXA - group), key=lambda x: (len(x), x)))


def scores(tree: list[str]) -> tuple[Fraction, ...]:
    if not isinstance(tree, list):
        raise ValueError("Each tree must be a list of split sides")
    splits = {canonical(side) for side in tree}
    if len(splits) != 3 or len(tree) != len(splits):
        raise ValueError("A binary gene tree requires three distinct internal splits")
    for a, b in combinations(map(frozenset, splits), 2):
        if a & b and a - b and b - a and TAXA - a - b:
            raise ValueError("Incompatible splits in the same tree")
    return tuple(Fraction(len(pairs & splits), 2) - len(bad & splits)
                 for pairs, bad in zip(ACROSS, LOSSES))


def infer_trees(trees: list[list[str]], alpha: Fraction) -> dict[str, object]:
    if not isinstance(trees, list) or not trees:
        raise ValueError("Supply a nonempty array of gene trees")
    if not 0 < alpha < 1:
        raise ValueError("The error probability must lie in (0,1)")
    n = len(trees)
    totals = [Fraction(0)] * 3
    for tree in trees:
        totals = [a + b for a, b in zip(totals, scores(tree))]
    order = sorted(range(3), key=totals.__getitem__, reverse=True)
    top, second = order[:2]
    gap = (totals[top] - totals[second]) / n
    # The rational inequality implies 2 exp(-2 n gap² / 9) ≤ alpha.
    certified = alpha * (1 + 2 * n * gap**2 / (9 * 256))**256 >= 2
    return {
        "pooled_scores": {ROOTS[i]: str(totals[i] / n) for i in range(3)},
        "gap": str(gap),
        "winner": ROOTS[top] if gap > 0 else None,
        "certified_topology": TOPOLOGIES[top] if certified else None,
        "error_level": str(alpha),
        "assumptions": "Independent, identically distributed true gene trees and "
                       "the resolved coalescent model with known cherries ab, cd, ef.",
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path, help="JSON array of gene trees")
    parser.add_argument("--alpha", type=Fraction, default=Fraction(1, 20))
    args = parser.parse_args()
    try:
        print(json.dumps(infer_trees(json.loads(args.input.read_text()), args.alpha), indent=2))
    except (ValueError, OSError) as error:
        parser.error(str(error))
