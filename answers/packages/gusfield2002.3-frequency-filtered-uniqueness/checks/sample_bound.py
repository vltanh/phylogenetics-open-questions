"""Exact conservative sample bound for a compatible, frequency-filtered matrix."""

import argparse
import json
from fractions import Fraction
from math import comb

p = argparse.ArgumentParser(description=__doc__)
p.add_argument("n", type=int, help="Number of diploid individuals")
p.add_argument(
    "--maf",
    type=Fraction,
    default=Fraction(1, 20),
    help="Minimum allele fraction among 2n copies, e.g. 1/20",
)
a = p.parse_args()
if a.n <= 0 or not 0 < a.maf <= Fraction(1, 2):
    p.error("require n>0 and 0<maf<=1/2")
z = 2 * a.n * a.maf
s = (z.numerator + z.denominator - 1) // z.denominator
q = Fraction(2**s * comb(a.n, s), comb(2 * a.n, s))
bound = min(Fraction(1), (2 * a.n // s) * q)
print(
    json.dumps(
        {
            "individuals": a.n,
            "labelled_chromosome_copies": 2 * a.n,
            "minimum_allele_count": s,
            "maximum_minimal_shores": 2 * a.n // s,
            "failure_upper_bound": float(bound),
            "uniqueness_lower_bound": float(1 - bound),
            "failure_bound_exact_fraction": str(bound),
            "scope": "Compatible matrices with the stated floor and uniform pairing without replacement",
        },
        indent=2,
    )
)
