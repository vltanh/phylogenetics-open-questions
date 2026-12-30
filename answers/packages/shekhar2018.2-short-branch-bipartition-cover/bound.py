#!/usr/bin/env python3
"""Conservative sample caps for bipartition cover by independent exact gene trees."""

import argparse
import json
from decimal import Decimal, ROUND_CEILING, ROUND_FLOOR, localcontext
from fractions import Fraction
from math import comb


def clade_floor(n):
    if n < 4:
        raise ValueError("n must be at least 4")
    m = n // 2
    return Fraction(4 if n % 2 == 0 else 2, (m + 2) * comb(2 * m, m))


def sample_cap(n, delta=Fraction(1, 20), precision=80, minimum_length=None):
    """Use an optional lower bound on every rooted internal population length."""
    delta = Fraction(delta)
    if not 0 < delta < 1:
        raise ValueError("delta must lie strictly between 0 and 1")
    f = None if minimum_length is None else Fraction(minimum_length)
    if f is not None and f <= 0:
        raise ValueError("the minimum branch length must be positive")
    if precision < 8:
        raise ValueError("decimal precision must be at least 8")
    rho = clade_floor(n)
    with localcontext() as ctx:
        ctx.prec = precision
        ctx.rounding = ROUND_FLOOR
        rate = Decimal(rho.numerator) / Decimal(rho.denominator)
        bound = "(n-3)*exp(-k*rho) <= delta"
        if f is not None:
            floor_f = Decimal(f.numerator) / Decimal(f.denominator)
            # Decimal.ln rounds to nearest. The next representable value bounds it above.
            long_rate = floor_f - Decimal(3).ln().next_plus()
            if long_rate > rate:
                rate = long_rate
                bound = "(n-3)*(3*exp(-f))^k <= delta"
        ctx.rounding = ROUND_CEILING
        ratio = Decimal((n - 3) * delta.denominator) / Decimal(delta.numerator)
        log_upper = ratio.ln().next_plus()
        cap = int((log_upper / rate).to_integral_value(rounding=ROUND_CEILING))
    return {
        "taxa": n, "failure_tolerance": str(delta), "clade_probability_floor": str(rho),
        "minimum_length": None if f is None else str(f), "sufficient_loci": cap,
        "guarantee": "Bipartition cover under independent exact MSC gene trees",
        "bound": bound, "decimal_precision": precision,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int)
    parser.add_argument("--delta", default="1/20")
    parser.add_argument("--minimum-length", help="lower bound in coalescent units")
    args = parser.parse_args()
    print(json.dumps(sample_cap(args.n, args.delta, minimum_length=args.minimum_length), indent=2))
