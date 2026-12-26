#!/usr/bin/env python3
"""Optimal complete-vertex-state accuracy in the homogeneous binary model.

Every internal vertex is hidden, including a degree-two root with uniform prior.
All n leaves are observed. Each of the 2*n-2 edges flips independently with
probability p. The tree shape does not affect this averaged optimal accuracy.

Exact evaluation takes O(log n) rational arithmetic operations. This is NOT a
constant-bit-cost bound: the exact result can require Theta(n) output bits even
at fixed rational p. No tree or leaf pattern is an input to this evaluation.
"""

from __future__ import annotations

import argparse
from decimal import Decimal, localcontext
from fractions import Fraction


def _validate(n: int, p: Fraction) -> None:
    if not isinstance(n, int) or isinstance(n, bool) or n < 1:
        raise ValueError("n must be a positive integer")
    if not isinstance(p, Fraction):
        raise TypeError("p must be a fractions.Fraction")
    if not 0 <= p <= Fraction(1, 2):
        raise ValueError("p must lie in [0, 1/2]")


def _multiply(a: tuple, b: tuple) -> tuple:
    return (a[0]*b[0] + a[1]*b[2], a[0]*b[1] + a[1]*b[3],
            a[2]*b[0] + a[3]*b[2], a[2]*b[1] + a[3]*b[3])


def accuracy_fraction(n: int, p: Fraction) -> Fraction:
    """Return the exact optimal success probability by 2x2 matrix powering."""
    _validate(n, p)
    if n == 1:
        return Fraction(1)
    q = 1 - p
    matrix = (q*q, 2*p*q*q*q, Fraction(1), Fraction(0))
    result = (Fraction(1), Fraction(0), Fraction(0), Fraction(1))
    exponent = n - 2
    while exponent:
        if exponent & 1:
            result = _multiply(result, matrix)
        exponent >>= 1
        if exponent:
            matrix = _multiply(matrix, matrix)
    return result[0]*q + result[1]


def log_accuracy_decimal(n: int, p: Fraction, precision: int = 80) -> Decimal:
    """Evaluate log accuracy from the two characteristic roots.

    This is high-precision numerical evaluation, not an interval certificate.
    Working with the logarithm avoids output underflow in ordinary regimes.
    """
    _validate(n, p)
    if precision < 20:
        raise ValueError("precision must be at least 20 decimal digits")
    if n == 1 or p == 0:
        return Decimal(0)
    with localcontext() as ctx:
        ctx.prec = precision + 15
        ctx.Emax = 999999999999999999
        ctx.Emin = -999999999999999999
        x = Decimal(p.numerator) / Decimal(p.denominator)
        q = 1 - x
        a, b = q*q, 2*x*q*q*q
        discriminant = (a*a + 4*b).sqrt()
        dominant = (a + discriminant) / 2
        other = (a - discriminant) / 2
        positive = (q - other) / discriminant
        correction = (dominant - q) / discriminant
        ratio_term = (other / dominant) ** (n - 1)
        value = ((n - 1) * dominant.ln() + positive.ln()
                 + (1 + correction / positive * ratio_term).ln())
        ctx.prec = precision
        return +value


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int, help="number of observed leaves")
    parser.add_argument("p", type=Fraction, help="edge flip probability, e.g. 1/100")
    parser.add_argument("--log", action="store_true", help="numerical log accuracy")
    parser.add_argument("--precision", type=int, default=80)
    args = parser.parse_args()
    print(log_accuracy_decimal(args.n, args.p, args.precision) if args.log
          else accuracy_fraction(args.n, args.p))


if __name__ == "__main__":
    main()
