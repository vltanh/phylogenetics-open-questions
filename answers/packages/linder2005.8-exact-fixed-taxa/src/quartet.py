"""Exact probability polynomials on the JC quartet 12|34."""
from fractions import Fraction
from itertools import product
from math import prod

EDGES = ((4, 0), (4, 1), (4, 5), (5, 2), (5, 3))
STATES = range(4)


def equality_pattern(pattern):
    labels = {}
    return tuple(labels.setdefault(state, len(labels)) for state in pattern)


def probability_polynomial(pattern):
    """Map edge masks to coefficients in a multilinear polynomial."""
    coefficients = {}
    for a, b in product(STATES, repeat=2):
        labels = (*pattern, a, b)
        slopes = [3 if labels[u] == labels[v] else -1 for u, v in EDGES]
        for mask in range(1 << len(EDGES)):
            coefficient = prod(s for i, s in enumerate(slopes) if mask & (1 << i))
            coefficients[mask] = coefficients.get(mask, 0) + coefficient
    return {mask: Fraction(value, 4 ** 6) for mask, value in coefficients.items() if value}


def evaluate(polynomial, point):
    return sum(value * prod(x for i, x in enumerate(point) if mask & (1 << i))
               for mask, value in polynomial.items())


def partial(polynomial, coordinate):
    bit = 1 << coordinate
    return {mask ^ bit: value for mask, value in polynomial.items() if mask & bit}


def cleared_partial(factors, counts, point, coordinate):
    values = [evaluate(p, point) for p in factors]
    slopes = [evaluate(partial(p, coordinate), point) for p in factors]
    return sum(count * slope * prod(values[:i] + values[i + 1:])
               for i, (count, slope) in enumerate(zip(counts, slopes, strict=True)))


def pair_path_agreement(attenuations):
    return Fraction(1, 4) + Fraction(3, 4) * prod(attenuations)
