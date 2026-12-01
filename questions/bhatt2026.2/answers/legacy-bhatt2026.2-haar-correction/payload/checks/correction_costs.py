#!/usr/bin/env python3
"""Exact rational envelope calculator; the Decimal display is rounded."""
from decimal import Decimal, localcontext
from fractions import Fraction
from math import factorial, prod
import argparse
import json


def correction_cost(n):
    if n < 1:
        raise ValueError("The leaf count must be positive")
    m = Fraction(2 ** (n - 1) * prod(2 ** j - 1 for j in range(1, n)),
                 factorial(n) * factorial(n - 1))
    pcat = Fraction(2 ** (n - 1), factorial(n) * factorial(n - 1))
    allcat = Fraction(2 ** (n - 1), 2 * factorial(n - 1)) if n >= 2 else Fraction(1)
    with localcontext() as ctx:
        ctx.prec = 40
        dec = lambda x: str(Decimal(x.numerator) / Decimal(x.denominator))
        return {"leaves": n, "envelope_exact": str(m), "acceptance_exact": str(1 / m),
                "envelope_decimal_rounded": dec(m), "acceptance_decimal_rounded": dec(1 / m),
                "one_caterpillar_mass_exact": str(pcat),
                "weight_second_moment_lower_exact": str(pcat * m),
                "all_caterpillar_second_moment_lower_exact": str(allcat * m),
                "all_caterpillar_second_moment_lower_decimal_rounded": dec(allcat * m)}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", nargs="+", type=int)
    args = parser.parse_args()
    print(json.dumps([correction_cost(n) for n in args.n], indent=2))
