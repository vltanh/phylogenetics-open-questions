#!/usr/bin/env python3
"""Evaluate the proved fixed-population PLR diameter using exact rational weights.

A species tree is JSON: a leaf is its nonnegative gene multiplicity; an
internal vertex is a two-element array. Zero-count leaves remain in the
species tree. Example: [[2, 0], [1, 3]]. This program is outside Lean's kernel.
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import json
from typing import NamedTuple


class Capacities(NamedTuple):
    genes: int
    represented_species: int
    edge_capacity: int


def capacities(tree: object) -> Capacities:
    """Return (m, k, J) in one postorder traversal, without listing genes."""
    if type(tree) is int:
        if tree < 0:
            raise ValueError("gene multiplicities must be nonnegative")
        return Capacities(tree, int(tree > 0), 0)
    if not isinstance(tree, list) or len(tree) != 2:
        raise ValueError("each species vertex must be an integer leaf or a two-child array")
    left, right = map(capacities, tree)
    return Capacities(
        left.genes + right.genes,
        left.represented_species + right.represented_species,
        left.edge_capacity + right.edge_capacity
        + max(left.genes - 1, 0) + max(right.genes - 1, 0),
    )


def diameter(tree: object, path_weight: Fraction, label_weight: Fraction) -> Fraction:
    """Exact maximum for a >= b >= 0; reject parameters outside the proved range."""
    if not 0 <= label_weight <= path_weight:
        raise ValueError("the proved formula requires path_weight >= label_weight >= 0")
    counts = capacities(tree)
    if counts.genes == 0:
        raise ValueError("the fixed gene population must be nonempty")
    return 2 * path_weight * counts.edge_capacity + 2 * label_weight * (
        counts.represented_species - 1
    )


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("tree", help="JSON species tree with gene counts at its leaves")
    parser.add_argument("--alpha", type=Fraction, help="normalized PLR weight in [1/2,1]")
    parser.add_argument("--path-weight", type=Fraction, help="independent path coefficient")
    parser.add_argument("--label-weight", type=Fraction, help="independent label coefficient")
    args = parser.parse_args()
    try:
        tree = json.loads(args.tree)
        if args.path_weight is not None or args.label_weight is not None:
            if args.path_weight is None or args.label_weight is None or args.alpha is not None:
                raise ValueError("provide both independent weights, or provide --alpha")
            a, b = args.path_weight, args.label_weight
        else:
            alpha = args.alpha if args.alpha is not None else Fraction(1, 2)
            if not Fraction(1, 2) <= alpha <= 1:
                raise ValueError("the proved PLR interval is 1/2 <= alpha <= 1")
            a, b = alpha, 1 - alpha
        value = diameter(tree, a, b)
        counts = capacities(tree)
        print(json.dumps({
            "genes": counts.genes,
            "represented_species": counts.represented_species,
            "edge_capacity": counts.edge_capacity,
            "path_weight": str(a),
            "label_weight": str(b),
            "diameter": str(value),
        }, indent=2))
    except (ValueError, TypeError, ZeroDivisionError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
