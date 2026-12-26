#!/usr/bin/env python3
"""Exact rational certificates for the published BNPP recurrence, not a tree solver."""
import argparse
import json
from fractions import Fraction


def shifted_row(b_max, c):
    if min(b_max, c) < 0:
        raise ValueError("Budgets must be nonnegative")
    row = [18 ** b + 1 for b in range(b_max + 1)]
    for _ in range(c):
        nxt = [2]
        for b in range(1, b_max + 1):
            nxt.append(nxt[-1] + row[b])
        row = nxt
    return row


def potential(b, c):
    return 18 ** b * Fraction(18, 17) ** c


def error_budget(b, c):
    return 3 * 2 ** b * Fraction(36, 17) ** c


def certificate(q):
    u = shifted_row(q, q)[q]
    p = Fraction(324, 17) ** q
    e = 3 * Fraction(72, 17) ** q
    return {
        "q": q,
        "shifted_cost": u,
        "cost": u - 1,
        "sharp_reference": str(p),
        "error_allowance": str(e),
        "actual_error": str(abs(u - p)),
        "relative_error": str(abs(u - p) / p),
        "enclosure_pass": abs(u - p) <= e,
        "rate_pass": p / 3 <= u <= 2 * p,
        "scope": "abstract recurrence certificate; not a BNPP runtime measurement",
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--q", type=int, default=10)
    args = parser.parse_args()
    if args.q < 0:
        parser.error("--q must be nonnegative")
    print(json.dumps(certificate(args.q), indent=2))
