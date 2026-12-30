#!/usr/bin/env python3
"""Compute strand contrast scores of exact joint probability tables."""
import argparse
from fractions import Fraction as F
from itertools import combinations
import json
from pathlib import Path

from fibres import C


def solve(a, b):
    """Gaussian elimination over the rational numbers."""
    n = len(a)
    rows = [list(map(F, row)) + [F(rhs)] for row, rhs in zip(a, b, strict=True)]
    if any(len(row) != n + 1 for row in rows):
        raise ValueError("expected a square matrix")
    for k in range(n):
        i = next((r for r in range(k, n) if rows[r][k]), None)
        if i is None:
            raise ValueError("singular table")
        rows[i], rows[k] = rows[k], rows[i]
        rows[k] = [x / rows[k][k] for x in rows[k]]
        for r in range(n):
            if r != k:
                rows[r] = [x - rows[r][k]*y for x, y in zip(rows[r], rows[k])]
    return [row[-1] for row in rows]


def score(joint, c=C):
    n = len(c)
    if sorted(c) != list(range(n)):
        raise ValueError("invalid complement permutation")
    if len(joint) != n or any(len(row) != n for row in joint):
        raise ValueError("expected a joint table indexed by the states")
    table = [list(map(F, row)) for row in joint]
    if min(map(min, table)) < 0 or sum(map(sum, table)) != 1:
        raise ValueError("invalid probability table")
    rev = [[table[i][j] for j in c] for i in c]
    rhs = list(map(sum, table))
    v = solve(rev, rhs)
    return sum(sum(x*y for x, y in zip(row, v)) for row in table)


def analyze(data):
    """List all root-spanning pairs for exact data satisfying the model."""
    labels = data["taxa"]
    if not all(isinstance(x, str) for x in labels) or len(set(labels)) != len(labels):
        raise ValueError("expected distinct taxon names")
    pairs = list(combinations(labels, 2))
    if not pairs or len(pairs) != len(data["tables"]):
        raise ValueError("expected one table for each unordered pair")
    scores = [score(joint, data.get("complement", C)) for joint in data["tables"]]
    best = max(scores)
    return {"scores": list(map(str, scores)), "maximum": str(best),
            "root_pairs": [list(pair) for pair, val in zip(pairs, scores) if val == best]}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    print(json.dumps(analyze(json.loads(parser.parse_args().input.read_text(), parse_float=F)),
                     indent=2))
