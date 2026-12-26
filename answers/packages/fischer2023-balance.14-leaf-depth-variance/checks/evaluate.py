#!/usr/bin/env python3
"""Exact closed mean and variance of leaf-depth variance under Yule and PDA.

Usage: python checks/evaluate.py 100 --model both
Only Python's standard library is required. Arithmetic is exact; the running
products and harmonic sums take O(n) rational operations and O(1) registers.
This is arithmetic-operation complexity, not a bit-complexity bound.
"""
from argparse import ArgumentParser
from fractions import Fraction as F
import json
import sys


def moments(n: int, model: str) -> tuple[F, F]:
    if n < 1:
        raise ValueError("the number of leaves must be positive")
    if model == "Yule":
        h = k = F(0)
        for j in range(1, n + 1):
            h += F(1, j)
            k += F(1, j * j)
        mean = F(2 * (n + 1), n) * h - 5 + F(1, n)
        variance = (
            F(124 * n**3 + 1095 * n**2 + 2336 * n - 27, 9 * n**3)
            - F(8 * (n + 1), n**2) * h**2
            - F(2 * (13 * n**2 + 98 * n + 77), n**3) * h
            - F(4 * (n**2 - 1), n**2) * k
        )
    elif model == "PDA":
        ratio = F(1)
        for j in range(1, n):
            ratio *= F(2 * j, 2 * j - 1)
        mean = F(n - 1, 6 * n) * (-3 * ratio + 4 * n - 2)
        variance = (
            -F((n - 1)**2, 4 * n**2) * ratio**2
            + ratio * (-F(11 * n, 24) - F(47, 48) + F(5, 6 * n)
                       + F(35, 48 * n**2) - F(1, 8 * n**3))
            + F(8 * n**2, 45) + F(244 * n, 105) - F(754, 315)
            - F(1, 15 * n) - F(26, 63 * n**2) + F(13, 35 * n**3)
        )
    else:
        raise ValueError("model must be Yule or PDA")
    return mean, variance


def main() -> None:
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int)
    parser.add_argument("--model", choices=("Yule", "PDA", "both"), default="both")
    args = parser.parse_args()
    if args.n < 1:
        parser.error("n must be at least 1")
    laws = ("Yule", "PDA") if args.model == "both" else (args.model,)
    # Exact computed integers may exceed Python 3.11's default decimal-output cap.
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    rows = []
    for law in laws:
        mean, variance = moments(args.n, law)
        rows.append({"n": args.n, "model": law, "mean": str(mean),
                     "variance": str(variance), "second_moment": str(variance + mean**2)})
    print(json.dumps(rows, indent=2))


if __name__ == "__main__":
    main()
