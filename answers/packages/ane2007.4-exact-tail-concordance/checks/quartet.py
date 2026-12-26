"""Exact synthetic quartet CFN marginal likelihood under Beta(shape, 1) fidelities."""

from collections import defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import prod


@lru_cache(maxsize=None)
def site_polynomial(split, signs):
    other = split + 1
    result = {(0,)*5: Fraction(1, 8), (1,1,1,1,0): Fraction(prod(signs), 8)}
    for i, j in combinations(range(4), 2):
        across = (i in (0, other)) != (j in (0, other))
        powers = tuple(int(k in (i, j)) for k in range(4)) + (int(across),)
        result[powers] = Fraction(signs[i]*signs[j], 8)
    return result


@lru_cache(maxsize=None)
def quartet_evidence(split, sites, shape):
    """Sites are folded four-sign patterns with first sign fixed to positive."""
    shape = Fraction(shape)
    if shape <= 0 or split not in range(3):
        raise ValueError("need a positive Beta shape and a valid quartet resolution")
    poly = {(0,)*5: Fraction(1)}
    for signs in sites:
        if len(signs) != 4 or signs[0] != 1 or set(signs) - {1, -1}:
            raise ValueError("each site must be a folded sign pattern")
        next_poly = defaultdict(Fraction)
        for a, x in poly.items():
            for b, y in site_polynomial(split, signs).items():
                next_poly[tuple(i+j for i, j in zip(a, b, strict=True))] += x*y
        poly = {k: v for k, v in next_poly.items() if v}
    return sum(coefficient * prod(shape / (shape + exponent) for exponent in powers)
               for powers, coefficient in poly.items())
