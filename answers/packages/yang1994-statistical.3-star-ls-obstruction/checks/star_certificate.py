#!/usr/bin/env python3
"""Exact OLS star certificate for a supplied compatible family of splits.

Input JSON: {"distances": [[0, "2/3", ...], ...], "splits": [[0,1], ...]}.
No floating-point comparisons are used. This is an independently checked
prototype, not code extracted from Lean.
"""
from __future__ import annotations

import argparse
from fractions import Fraction as Q
import json
from pathlib import Path


def compatible(a: frozenset[int], b: frozenset[int], universe: frozenset[int]) -> bool:
    return not a & b or a <= b or b <= a or a | b == universe


def fit_star(distances: list[list[Q]]) -> tuple[list[Q], list[list[Q]], Q]:
    n = len(distances)
    if n < 3 or any(len(row) != n for row in distances):
        raise ValueError("A square distance matrix with n >= 3 is required.")
    if any(distances[i][i] != 0 for i in range(n)):
        raise ValueError("Distance matrix diagonal must be zero.")
    if any(distances[i][j] != distances[j][i] for i in range(n) for j in range(n)):
        raise ValueError("Distance matrix must be symmetric.")
    rows = list(map(sum, distances))
    total_pairs = sum(rows) / 2
    p = [(r - total_pairs / (n-1)) / (n-2) for r in rows]
    residual = [[Q(0) if i == j else distances[i][j] - p[i] - p[j]
                 for j in range(n)] for i in range(n)]
    if any(sum(row) for row in residual):
        raise ArithmeticError("The exact normal equations failed.")
    rss = sum(residual[i][j]**2 for i in range(n) for j in range(i+1, n))
    return p, residual, rss


def certificate(payload: dict) -> dict:
    distances = [[Q(str(x)) for x in row] for row in payload["distances"]]
    n = len(distances)
    universe = frozenset(range(n))
    splits = [frozenset(s) for s in payload["splits"]]
    if any(not s <= universe or not 2 <= len(s) <= n-2 for s in splits):
        raise ValueError("Every internal split must have at least two taxa on each side.")
    if any(not compatible(a, b, universe) for a in splits for b in splits):
        raise ValueError("Supplied splits are not a compatible topology.")
    p, residual, rss = fit_star(distances)
    scores = [sum(residual[i][j] for i in range(n) for j in range(i+1, n)
                  if (i in s) != (j in s)) for s in splits]
    result = {
        "n": n,
        "star_pendants": list(map(str, p)),
        "star_rss": str(rss),
        "edge_scores": list(map(str, scores)),
        "scope": "Unweighted OLS; exact rational arithmetic; supplied split cone only.",
        "nonnegative_star": all(v >= 0 for v in p),
        "star_optimal_with_unrestricted_pendants": all(v <= 0 for v in scores),
    }
    if not result["nonnegative_star"]:
        result["nonnegative_pendant_conclusion"] = "Not certified: fitted star has a negative pendant."
    elif all(v <= 0 for v in scores):
        result["nonnegative_pendant_conclusion"] = "Star is globally optimal on this topology."
    else:
        index = next(k for k, value in enumerate(scores) if value > 0)
        s, c = splits[index], scores[index]
        q = Q(len(s) * (n-len(s)))
        t = c/(q+1)
        improvement = 2*t*c-t*t*q
        assert t > 0 and improvement > 0
        result["nonnegative_pendant_conclusion"] = "A positive internal edge improves the star."
        result["witness"] = {
            "split_index": index,
            "internal_length": str(t),
            "pendants": list(map(str, p)),
            "rss_improvement": str(improvement),
        }
    return result


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    args = parser.parse_args()
    print(json.dumps(certificate(json.loads(args.input.read_text())), indent=2))


if __name__ == "__main__":
    main()
