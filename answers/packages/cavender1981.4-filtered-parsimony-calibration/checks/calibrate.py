#!/usr/bin/env python3
"""Exact fixed-sample calibration for an ascertained binary quartet.

The sample size counts ALL NONCONSTANT columns, including singleton columns.
The three counts are the numbers of binary 2+2 patterns supporting each split.
The test declares the unique largest count only when its gap to the next largest
has a Binomial(n,1/3) upper tail at most alpha.

This command is a reference implementation; it is not extracted from Lean.
"""
from fractions import Fraction
from math import comb
import argparse
import json


def binomial_tail(n: int, k: int) -> Fraction:
    if n < 0:
        raise ValueError("sample size must be nonnegative")
    if k <= 0:
        return Fraction(1)
    if k > n:
        return Fraction(0)
    return Fraction(sum(comb(n, j) * 2 ** (n - j) for j in range(k, n + 1)), 3**n)


def critical_gap(n: int, alpha: Fraction) -> int:
    if not 0 < alpha < 1:
        raise ValueError("alpha must lie strictly between zero and one")
    denominator = 3**n
    upper = denominator
    for k in range(n + 1):
        if Fraction(upper, denominator) <= alpha:
            return k
        upper -= comb(n, k) * 2 ** (n - k)
    return n + 1


def calibrate(n: int, votes: tuple[int, int, int], alpha: Fraction) -> dict:
    if n < 0 or any(c < 0 for c in votes) or sum(votes) > n:
        raise ValueError("nonnegative split counts must sum to at most the number of variable columns")
    order = sorted(range(3), key=lambda j: votes[j], reverse=True)
    gap = votes[order[0]] - votes[order[1]]
    tail = binomial_tail(n, gap)
    threshold = critical_gap(n, alpha)
    return {
        "nonconstant_columns": n,
        "split_counts": dict(zip(("01|23", "02|13", "03|12"), votes)),
        "winning_split": ("01|23", "02|13", "03|12")[order[0]] if gap > 0 else None,
        "gap_to_runner_up": gap,
        "worst_case_p_value": str(tail),
        "p_value_decimal": float(tail),
        "alpha": str(alpha),
        "critical_gap": threshold,
        "declare_winner": gap > 0 and gap >= threshold,
        "scope": "fixed sample size; stationary binary quartet; all nonconstant patterns retained",
    }


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("n", type=int, help="number of all nonconstant columns")
    ap.add_argument("votes", type=int, nargs=3, metavar="COUNT")
    ap.add_argument("--alpha", type=Fraction, default=Fraction(1, 20))
    args = ap.parse_args()
    try:
        result = calibrate(args.n, tuple(args.votes), args.alpha)
    except ValueError as err:
        ap.error(str(err))
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
