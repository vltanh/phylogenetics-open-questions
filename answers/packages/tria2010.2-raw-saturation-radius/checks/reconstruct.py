"""Exact interval feasibility for raw Hamming quartets under a diameter cap."""

import argparse
from fractions import Fraction as Q
from itertools import combinations
import json
from pathlib import Path


def insert_bound(bounds, lhs, rhs):
    """Store `lhs * lengths <= -log(rhs)`, retaining its strongest duplicate."""
    if any(lhs):
        bounds[lhs] = max(rhs, bounds.get(lhs, Q(0)))
        return True
    return rhs <= 1


def feasible(bounds):
    """Fourier–Motzkin elimination without evaluating any logarithms."""
    while bounds:
        width = len(next(iter(bounds)))
        pos_counts = [sum(row[j] > 0 for row in bounds) for j in range(width)]
        neg_counts = [sum(row[j] < 0 for row in bounds) for j in range(width)]
        column = min(range(width), key=lambda j: pos_counts[j] * neg_counts[j])
        positive, negative, next_bounds = [], [], {}
        for row, rhs in bounds.items():
            value = row[column]
            reduced = row[:column] + row[column + 1:]
            if value > 0:
                positive.append((value, reduced, rhs))
            elif value < 0:
                negative.append((-value, reduced, rhs))
            elif not insert_bound(next_bounds, reduced, rhs):
                return False
        for scale_p, row_p, rhs_p in positive:
            for scale_n, row_n, rhs_n in negative:
                lhs = tuple(scale_n*a + scale_p*b for a, b in zip(row_p, row_n))
                rhs = rhs_p**scale_n * rhs_n**scale_p
                if not insert_bound(next_bounds, lhs, rhs):
                    return False
        bounds = next_bounds
    return True


def quartet_support(quartet, interval, max_internal_fidelity):
    """Return supported splits, coded by the side containing the first taxon."""
    found = []
    for partner in range(1, 4):
        left = {0, partner}
        bounds = {}
        for edge in range(5):
            row = tuple(-int(i == edge) for i in range(5))
            bounds[row] = 1 / max_internal_fidelity if edge == 4 else Q(1)
        for i, j in combinations(range(4), 2):
            lo, hi = interval[frozenset((quartet[i], quartet[j]))]
            crossing = (i in left) != (j in left)
            row = tuple(int(edge in (i, j)) for edge in range(4)) + (int(crossing),)
            insert_bound(bounds, row, lo)
            insert_bound(bounds, tuple(-a for a in row), 1 / hi)
        if feasible(bounds):
            found.append(frozenset(quartet[i] for i in left))
    return found


def assemble(taxa, supported):
    """Recover a tree from unique compatible quartet resolutions."""
    def replace(tree, a, b):
        if isinstance(tree, str):
            return (a, b) if tree == a else tree
        return tuple(replace(child, a, b) for child in tree)

    def recurse(leaves):
        if len(leaves) == 3:
            return leaves
        leaf_set = frozenset(leaves)
        for a, b in combinations(leaves, 2):
            pair = frozenset((a, b))
            if all(supported[pair | frozenset(outside)] in (pair, frozenset(outside))
                   for outside in combinations(sorted(leaf_set - pair), 2)):
                reduced = tuple(leaf for leaf in leaves if leaf != b)
                outcome = recurse(reduced)
                return None if outcome is None else replace(outcome, a, b)
        return None

    tree = recurse(tuple(sorted(taxa)))
    if tree is None:
        return None
    sides = []

    def collect(node):
        if isinstance(node, str):
            return frozenset((node,))
        side = frozenset().union(*(collect(child) for child in node))
        sides.append(side)
        return side

    collect(tree)
    for quartet, side in supported.items():
        if not any(quartet & block in (side, quartet - side) for block in sides):
            return None
    return tree


def reconstruct(taxa, hamming, states, min_fidelity, max_internal_fidelity, tolerance):
    if states < 2 or not 0 < min_fidelity < max_internal_fidelity < 1 or tolerance < 0:
        raise ValueError("require states >= 2, 0 < min_fidelity < max_internal_fidelity < 1, tolerance >= 0")
    if len(taxa) < 4 or len(set(taxa)) != len(taxa) or any(not isinstance(a, str) for a in taxa):
        raise ValueError("require at least four distinct taxon names")
    if len(hamming) != len(taxa) or any(len(row) != len(taxa) for row in hamming):
        raise ValueError("the Hamming matrix must have one row and column per taxon")
    scale = 1 - Q(1, states)
    interval = {}
    for i, j in combinations(range(len(taxa)), 2):
        observed = Q(str(hamming[i][j]))
        if observed != Q(str(hamming[j][i])):
            raise ValueError("the Hamming matrix must be symmetric")
        r = 1 - observed / scale
        epsilon = tolerance / scale
        lo, hi = max(min_fidelity, r-epsilon), min(Q(1), r+epsilon)
        if lo > hi:
            return {"status": "infeasible_pair", "pair": (taxa[i], taxa[j])}
        interval[frozenset((taxa[i], taxa[j]))] = (lo, hi)
    support = {}
    for quartet in combinations(sorted(taxa), 4):
        found = quartet_support(quartet, interval, max_internal_fidelity)
        if len(found) != 1:
            return {
                "status": "infeasible_quartet" if not found else "ambiguous_quartet",
                "quartet": quartet,
                "splits": [tuple(sorted(side)) for side in found],
            }
        support[frozenset(quartet)] = found[0]
    tree = assemble(taxa, support)
    if tree is None:
        return {"status": "inconsistent_quartets"}
    return {"status": "topology_certified", "tree": tree, "quartets": len(support)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    args = parser.parse_args()
    try:
        data = json.loads(args.input.read_text())
        out = reconstruct(data["taxa"], data["hamming"], data["states"],
                          Q(str(data["min_fidelity"])), Q(str(data["max_internal_fidelity"])),
                          Q(str(data["tolerance"])))
    except (KeyError, TypeError, ValueError, ZeroDivisionError) as error:
        parser.error(str(error))
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
