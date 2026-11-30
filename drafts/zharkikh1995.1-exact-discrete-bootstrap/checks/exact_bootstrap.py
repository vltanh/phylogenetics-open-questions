#!/usr/bin/env python3
"""Exact discrete plurality bootstrap responses, with explicit tie rules.

Input probabilities are rational strings; target is category 0.  The algorithm
returns every response for sample sizes 1..M.  No Monte Carlo, normal
approximation, or assumption of equally probable rivals is used.
"""
from __future__ import annotations

import argparse
import json
from collections import defaultdict
from fractions import Fraction
from math import lcm


def responses(probabilities, maximum: int, tie: str = "uniform"):
    p = tuple(Fraction(x) for x in probabilities)
    if not p or any(x < 0 for x in p) or sum(p) != 1:
        raise ValueError("Supply nonnegative probabilities with sum exactly one.")
    if maximum < 1 or tie not in {"uniform", "strict", "weak"}:
        raise ValueError("maximum must be positive; tie is uniform, strict, or weak.")
    denominator = lcm(*(x.denominator for x in p))
    weights = tuple(int(x * denominator) for x in p)
    # Pascal's triangle and repeated multiplication make each table update
    # a constant number of exact integer operations.  This is not a bit bound.
    choose = [[1]]
    for n in range(1, maximum + 1):
        previous = choose[-1]
        choose.append([1] + [previous[a-1] + previous[a]
                             for a in range(1, n)] + [1])
    powers = []
    for weight in (*weights, denominator):
        row = [1]
        for _ in range(maximum):
            row.append(row[-1] * weight)
        powers.append(row)
    answers = [Fraction(0) for _ in range(maximum + 1)]
    updates = 0
    largest_table = 0
    # D(s,h) is the integer weight of ordered rival words of length s,
    # all occupancies <= j, with exactly h occupancies equal to j.
    for j in range(1, maximum + 1):
        cap = maximum - j
        table = {(0, 0): 1}
        for rival in range(1, len(weights)):
            new = defaultdict(int)
            for (s, h), value in table.items():
                for a in range(min(j, cap - s) + 1):
                    new[s + a, h + int(a == j)] += (
                        choose[s+a][a] * powers[rival][a] * value
                    )
                    updates += 1
            table = dict(new)
            largest_table = max(largest_table, len(table))
        for (s, h), value in table.items():
            m = s + j
            if tie == "strict" and h:
                continue
            tie_denominator = h + 1 if tie == "uniform" else 1
            answers[m] += Fraction(
                choose[m][j] * powers[0][j] * value,
                powers[-1][m] * tie_denominator,
            )
    return answers[1:], {"updates": updates, "largest_table": largest_table}


def low_scale_moments(probabilities):
    p, *q = map(Fraction, probabilities)
    s2 = sum(x * x for x in q)
    s3 = sum(x ** 3 for x in q)
    b3 = p * (1 + p - p * p - s2)
    b4 = p + 3*p*p - 5*p**3 + 2*p**4 - 3*p*s2 + 2*p*s3
    effective = (1-p)**2/s2 if s2 else None
    return {"B1": p, "B2": p, "B3": b3, "B4": b4,
            "rival_square_sum": s2, "rival_cube_sum": s3,
            "effective_rivals": effective}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("probabilities", nargs="+", help="Target first, e.g. 1/2 1/4 1/4")
    parser.add_argument("--maximum", type=int, default=40)
    parser.add_argument("--tie", choices=["uniform", "strict", "weak"], default="uniform")
    args = parser.parse_args()
    result, work = responses(args.probabilities, args.maximum, args.tie)
    print(json.dumps({"tie": args.tie, "response": [str(x) for x in result],
                      "work": work}, indent=2))


if __name__ == "__main__":
    main()
