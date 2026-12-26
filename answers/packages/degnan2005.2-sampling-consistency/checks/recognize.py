#!/usr/bin/env python3
"""Exact initial-rate recognizer. JSON input is a square matrix of rational strings.

Returns a block decomposition or a three-label obstruction. The prototype is not
extracted from Lean. Arithmetic uses fractions; operation count is quadratic.
"""
from fractions import Fraction as F
from itertools import combinations
import argparse
import json


def initial_rule(a, b, c):
    return (a == 0 or b == c) and (b == 0 or a == c) and (c == 0 or a == b)


def triple_certificate(q, vertices):
    for i, j, k in combinations(sorted(set(vertices)), 3):
        a, b, c = q[i][j], q[i][k], q[j][k]
        if not initial_rule(a, b, c):
            return {"valid": False, "triple": [i, j, k],
                    "rates_12_13_23": [str(a), str(b), str(c)]}
    raise AssertionError("the violated block rule must expose a triple")


def recognize(matrix):
    q = [[F(x) for x in row] for row in matrix]
    n = len(q)
    if any(len(row) != n for row in q):
        raise ValueError("matrix must be square")
    if any(q[i][i] != 0 for i in range(n)):
        raise ValueError("diagonal entries must be zero")
    if any(q[i][j] < 0 or q[i][j] != q[j][i] for i in range(n) for j in range(n)):
        raise ValueError("matrix must be symmetric and nonnegative")
    unseen = set(range(n))
    blocks = []
    while unseen:
        r = min(unseen)
        block = {r} | {j for j in unseen if q[r][j] > 0}
        rest = set(range(n)) - block
        anchor = next(iter(block - {r}), None)
        rate = q[r][anchor] if anchor is not None else F(0)
        for i, j in combinations(sorted(block), 2):
            if q[i][j] != rate:
                return triple_certificate(q, [r, anchor, i, j])
        for i in block:
            for j in rest:
                if q[i][j] != 0:
                    return triple_certificate(q, [r, i, j])
        blocks.append({"labels": sorted(block), "rate": str(rate)})
        unseen -= block
    return {"valid": True, "blocks": blocks}


def check_certificate(matrix, result):
    """Independent certificate verifier, with no invocation of recognize."""
    q = [[F(x) for x in row] for row in matrix]
    n = len(q)
    if result["valid"]:
        labels = [i for b in result["blocks"] for i in b["labels"]]
        if sorted(labels) != list(range(n)):
            return False
        owner = {i: k for k, b in enumerate(result["blocks"]) for i in b["labels"]}
        rates = [F(b["rate"]) for b in result["blocks"]]
        return all(q[i][j] == (rates[owner[i]] if i != j and owner[i] == owner[j] else 0)
                   for i in range(n) for j in range(n))
    i, j, k = result["triple"]
    return (len({i, j, k}) == 3 and all(0 <= z < n for z in (i, j, k))
            and not initial_rule(q[i][j], q[i][k], q[j][k]))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("matrix", help="JSON matrix path")
    args = parser.parse_args()
    with open(args.matrix) as f:
        matrix = json.load(f)
    result = recognize(matrix)
    assert check_certificate(matrix, result)
    print(json.dumps(result, indent=2))
