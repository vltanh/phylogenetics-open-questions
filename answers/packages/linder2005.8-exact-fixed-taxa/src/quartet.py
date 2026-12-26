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


def key_indices(pattern):
    """Least position of each observed state."""
    first = {}
    return tuple(first.setdefault(state, i) for i, state in enumerate(pattern))


def packed_site(pattern, point, r):
    """Exact quartet evaluation using one extra entry for all unobserved states."""
    if len(pattern) != 4 or len(point) != 5:
        raise ValueError('expected a quartet and its edge attenuations')
    if not isinstance(r, int) or r < 2 or any(not 0 <= a < r for a in pattern):
        raise ValueError('invalid alphabet or state index')
    if any(not 0 <= x <= 1 for x in point):
        raise ValueError('attenuations must lie in the closed cube')
    key = key_indices(pattern)
    seen = sorted(set(key))
    slots = [*seen, None]
    uniform = Fraction(1, r)

    def total(v):
        return sum(v[i] for i in seen) + (r - len(seen)) * v[None]

    def tip(i, x):
        return {a: (1 - x) * uniform + (x if a == key[i] else 0) for a in slots}

    def fork(u, v):
        return {a: u[a] * v[a] for a in slots}

    def edge(v, x):
        common = (1 - x) * uniform * total(v)
        return {a: common + x * v[a] for a in slots}

    x0, x1, x2, x3, x4 = map(Fraction, point)
    left = fork(tip(0, x0), tip(1, x1))
    right = fork(tip(2, x3), tip(3, x4))
    return uniform * total(fork(left, edge(right, x2)))


def threshold_rejected(r, count, threshold):
    """Sufficient rejection using the alignment length and a rational threshold."""
    if r < 2 or count < 0:
        raise ValueError('invalid alphabet or site count')
    threshold = Fraction(threshold)
    if threshold <= 0:
        return False
    a, b = threshold.numerator, threshold.denominator
    return count >= b.bit_length() or a * r**count > b
