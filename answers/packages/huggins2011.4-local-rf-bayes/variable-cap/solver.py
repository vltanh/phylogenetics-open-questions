"""Solve the antipodally paired, midpoint-cap RF problem of Theorem 2.

Pass a JSON sign matrix as a file argument. All arithmetic is integral.
"""
import argparse
import json
from itertools import product
from pathlib import Path


def dot(a, b):
    return sum(x * y for x, y in zip(a, b, strict=True))


def tree_splits(choices):
    """Return nontrivial split sides avoiding the extra outgroup 'out'."""
    sides = []
    prefix = ["s"]
    for j, choice in enumerate(choices, 1):
        group = [f"{symbol}{j}" for symbol in "abc"]
        sides.append(group)
        sides.append([group[0], group[1 if choice == 1 else 2]])
        prefix.extend(group)
        if j < len(choices):
            sides.append(prefix.copy())
    return sides


def solve(matrix):
    if not isinstance(matrix, list) or not matrix or not all(
        isinstance(row, list) and row for row in matrix
    ):
        raise ValueError("expected a nonempty list of nonempty rows")
    m, d = len(matrix), len(matrix[0])
    if any(len(row) != d or any(type(x) is not int or x not in (-1, 1)
                               for x in row) for row in matrix):
        raise ValueError("expected a rectangular matrix of signs (+1 or -1)")
    rows = matrix if d <= m else list(zip(*matrix, strict=True))
    best = -1
    for candidate in product((-1, 1), repeat=min(d, m)):
        products = [dot(row, candidate) for row in rows]
        score = sum(map(abs, products))
        if score > best:
            best = score
            choices = candidate if d <= m else tuple(1 if t >= 0 else -1 for t in products)
    return {"signs": choices, "raw_cap": d, "total_loss": 2 * m * d - best,
            "observations": 2 * m, "outgroup": "out", "nontrivial_splits": tree_splits(choices)}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("matrix", type=Path)
    args = parser.parse_args()
    print(json.dumps(solve(json.loads(args.matrix.read_text())), indent=2))
