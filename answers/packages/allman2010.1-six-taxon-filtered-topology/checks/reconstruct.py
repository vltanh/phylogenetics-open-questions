"""Exact quartet reconstruction from an informative rational pattern table."""

import argparse
import json
from fractions import Fraction
from itertools import combinations, product
from pathlib import Path


def rank(rows):
    """Gaussian elimination over the rationals."""
    rows = [list(row) for row in rows]
    pivot_row = 0
    for column in range(len(rows[0])):
        pivot = next(
            (i for i in range(pivot_row, len(rows)) if rows[i][column]), None
        )
        if pivot is None:
            continue
        rows[pivot_row], rows[pivot] = rows[pivot], rows[pivot_row]
        for row in rows[pivot_row + 1 :]:
            multiplier = row[column] / rows[pivot_row][column]
            for j in range(column, len(row)):
                row[j] -= multiplier * rows[pivot_row][j]
        pivot_row += 1
    return pivot_row


def rectangle(n, k, weights, quartet, anchors, a=0, b=1):
    """Use table entries whose symbols at the quartet and anchor leaves are fixed."""
    rows = [pair for pair in product(range(k), repeat=2) if a in pair]
    cols = [pair for pair in product(range(k), repeat=2) if b in pair]
    fixed = (*quartet, *anchors)
    free = [leaf for leaf in range(n) if leaf not in fixed]

    def entry(row, col):
        states = [0] * n
        for leaf, state in zip(fixed, (*row, *col, a, b), strict=True):
            states[leaf] = state
        total = Fraction()
        for tail in product(range(k), repeat=len(free)):
            for leaf, state in zip(free, tail, strict=True):
                states[leaf] = state
            total += weights[tuple(states)]
        return total

    return [[entry(row, col) for col in cols] for row in rows]


def reconstruct(n, k, weights):
    """Return sorted quartets, their chosen resolution or star, and three ranks."""
    if n < 6 or k < 2:
        raise ValueError("reconstruction requires at least six leaves and two states")
    result = []
    for leaves in combinations(range(n), 4):
        i, j, l, m = leaves
        candidates = ((i, j, l, m), (i, l, j, m), (i, m, j, l))
        anchors = tuple(leaf for leaf in range(n) if leaf not in leaves)[:2]
        ranks = [rank(rectangle(n, k, weights, q, anchors)) for q in candidates]
        matching = [s for s, r in enumerate(ranks) if r == k]
        if len(matching) not in (1, 3) or not set(ranks) <= {k, 2 * k - 1}:
            raise ValueError(f"quartet {leaves} has incompatible population ranks {ranks}")
        resolution = None if len(matching) == 3 else candidates[matching[0]]
        result.append({"quartet": leaves, "resolution": resolution, "ranks": ranks})
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("json_table", type=Path)
    args = parser.parse_args()
    table = json.loads(args.json_table.read_text())
    weights = {tuple(row["pattern"]): Fraction(row["weight"]) for row in table["patterns"]}
    print(json.dumps(reconstruct(table["taxa"], table["states"], weights), indent=2))


if __name__ == "__main__":
    main()
