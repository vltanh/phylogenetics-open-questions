#!/usr/bin/env python3
"""Check a finite support of displayed-tree distance triples.

Rows are D01, D02, D12. Exact decimal numbers and rational strings are accepted.
The covariance summary uses the supplied weights or uniform empirical frequencies.
"""

from argparse import ArgumentParser
from fractions import Fraction as F
from itertools import combinations
import json
from pathlib import Path


def arms(row):
    if len(row) != 3:
        raise ValueError("Each distance row needs D01, D02, D12")
    a, b, c = (F(str(x)) for x in row)
    lengths = ((a + b - c) / 2, (a + c - b) / 2, (b + c - a) / 2)
    if min(lengths) < 0:
        raise ValueError("Invalid tripod metric")
    return lengths


def missing_pair(points):
    """Return an absent combination of observed arm values."""
    for i, j in combinations(range(3), 2):
        pairs = {(p[i], p[j]) for p in points}
        xs = {a for a, _ in pairs}
        ys = {b for _, b in pairs}
        if len(pairs) < len(xs) * len(ys):
            for x in sorted(xs):
                for y in sorted(ys):
                    if (x, y) not in pairs:
                        return {"ports": [i, j], "arm_values": [str(x), str(y)]}
    return None


def analyze(rows, weights=None):
    if not rows:
        raise ValueError("No observed triples")
    points = [arms(row) for row in rows]
    if weights is None:
        weights = [F(1, len(rows))] * len(rows)
    weights = [F(str(w)) for w in weights]
    if len(points) != len(weights) or min(weights) <= 0 or sum(weights) != 1:
        raise ValueError("Require a positive weight for each row, summing to one")

    def mean(f):
        return sum(w * f(p) for w, p in zip(weights, points))

    witness = missing_pair(points)
    cov = {}
    for i, j in combinations(range(3), 2):
        mx, my = mean(lambda p: p[i]), mean(lambda p: p[j])
        cov[str(i) + str(j)] = str(mean(lambda p: p[i]*p[j]) - mx*my)
    return {
        "rectangular": witness is None,
        "absent_combination": witness,
        "covariances": cov,
        "interpretation": ("On the full support, rectangularity identifies a trivial center "
                           "for separated tree lengths and positive switching weights. "
                           "A finite sample may omit atoms."),
    }


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("path", type=Path)
    data = json.loads(parser.parse_args().path.read_text(), parse_float=str)
    print(json.dumps(analyze(data["rows"], data.get("weights")), indent=2))


if __name__ == "__main__":
    main()
