#!/usr/bin/env python3
"""Exact fixed-circle calibration from independent null non-exceedance probabilities.

Input JSON: {"n": 5, "cdf": {"0,2": "19/20", ...}}
Every polygon diagonal must occur. Boundary edges are omitted. Coordinates are
gaps between consecutive taxa, and diagonals encode nontrivial circular splits.
The routine does not estimate probabilities from sequence data.
"""
from __future__ import annotations
from fractions import Fraction
import argparse
import json
from math import prod


def diagonals(n):
    return [(i, j) for i in range(n) for j in range(i + 2, n)
            if (i, j) != (0, n - 1)]


def cross(a, b):
    i, j = a
    k, l = b
    return i < k < j < l or k < i < l < j


def calibrate_circle(n, q):
    if n < 3:
        raise ValueError("At least three taxa are required")
    coords = diagonals(n)
    if set(q) != set(coords):
        raise ValueError("Supply exactly all polygon diagonals")
    q = {e: Fraction(q[e]) for e in coords}
    if any(not 0 <= x <= 1 for x in q.values()):
        raise ValueError("Each non-exceedance probability must lie in [0,1]")
    D, pivot = {}, {}
    transitions = 0
    for i in range(n - 1):
        D[i, i + 1] = Fraction(1)
    for gap in range(2, n):
        for i in range(n - gap):
            j = i + gap
            candidates = [(D[i, k] * D[k, j], k) for k in range(i + 1, j)]
            transitions += len(candidates)
            value, k = max(candidates, key=lambda x: (x[0], -x[1]))
            D[i, j] = q.get((i, j), Fraction(1)) * value
            pivot[i, j] = k
    zeros = [e for e in coords if not q[e]]
    if zeros:
        vertex = zeros[0][0] + 1
        support = {e for e in coords if vertex in e}
    else:
        support = set()
        stack = [(0, n - 1)]
        while stack:
            i, j = stack.pop()
            if j == i + 1:
                continue
            k = pivot[i, j]
            if (i, j) in q:
                support.add((i, j))
            stack.extend(((i, k), (k, j)))
    outside = prod((q[e] for e in coords if e not in support), start=Fraction(1))
    if not zeros:
        assert outside == prod(q.values(), start=Fraction(1)) / D[0, n - 1]
    return {"size": 1 - outside, "outside_cdf": outside,
            "support": sorted(support), "table": D, "pivots": pivot,
            "transitions": transitions}


def verify_certificate(n, q, result):
    """Validate the pivots and check optimality of the support separately."""
    q = {e: Fraction(v) for e, v in q.items()}
    D, S = result["table"], set(map(tuple, result["support"]))
    if n < 3 or set(q) != set(diagonals(n)) or any(not 0 <= value <= 1 for value in q.values()):
        return False
    if not S <= set(q) or len(S) != n - 3 or len(S) != len(result["support"]):
        return False
    if any(cross(a, b) for a in S for b in S):
        return False
    if any(not any(cross(a, b) for a in S) for b in set(diagonals(n)) - S):
        return False
    if any(D[i, i + 1] != 1 for i in range(n - 1)):
        return False
    for gap in range(2, n):
        for i in range(n - gap):
            j = i + gap
            expected = q.get((i, j), 1) * max(D[i, k] * D[k, j]
                                               for k in range(i + 1, j))
            k = result["pivots"][i, j]
            if not i < k < j or D[i, j] != q.get((i, j), 1) * D[i, k] * D[k, j]:
                return False
            if D[i, j] != expected:
                return False
    if all(q.values()) and prod((q[e] for e in S), start=Fraction(1)) != D[0, n - 1]:
        return False
    outside = prod((q[e] for e in q if e not in S), start=Fraction(1))
    if not all(q.values()) and outside:
        return False
    return outside == result["outside_cdf"] and 1 - outside == result["size"]


def serializable(result):
    return {"null_size": str(result["size"]),
            "outside_nonexceedance": str(result["outside_cdf"]),
            "least_favorable_support": result["support"],
            "arithmetic_transitions": result["transitions"],
            "bellman_table": {f"{i},{j}": str(v) for (i, j), v in result["table"].items()},
            "pivots": {f"{i},{j}": k for (i, j), k in result["pivots"].items()}}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", help="JSON containing n and all diagonal CDF probabilities")
    args = parser.parse_args()
    with open(args.input) as f:
        data = json.load(f, parse_float=Fraction)
    q = {tuple(map(int, k.split(","))): Fraction(v) for k, v in data["cdf"].items()}
    result = calibrate_circle(data["n"], q)
    if not verify_certificate(data["n"], q, result):
        raise ValueError("Invalid Bellman certificate")
    print(json.dumps(serializable(result), indent=2))
