"""Exact one-step depth statistics from moments of Y = X(1-X)."""
from collections import defaultdict
from fractions import Fraction
from functools import cache
from itertools import combinations
from math import comb, prod


@cache
def symmetric_power(power):
    """Coefficients of X^power + (1-X)^power in Y."""
    if power == 0:
        return (2,)
    if power == 1:
        return (1,)
    first = symmetric_power(power - 1)
    second = symmetric_power(power - 2)
    degree = max(len(first), 1 + len(second))
    coefficients = [0] * degree
    for index, value in enumerate(first):
        coefficients[index] += value
    for index, value in enumerate(second, start=1):
        coefficients[index] -= value
    return tuple(coefficients)


def symmetric_moments(law, order):
    return tuple(sum(weight * (x * (1 - x)) ** j for weight, x in law)
                 for j in range(order + 1))


def mean_power_product(powers, moments):
    coefficients = [1]
    for power in powers:
        poly = symmetric_power(power)
        result = [0] * (len(coefficients) + len(poly) - 1)
        for i, a in enumerate(coefficients):
            for j, b in enumerate(poly):
                result[i+j] += a * b
        coefficients = result
    if len(coefficients) > len(moments):
        raise ValueError('More moments of the symmetric split fraction are required')
    return sum(value * moments[index] for index, value in enumerate(coefficients))


def subsets(items):
    return (subset for length in range(len(items) + 1) for subset in combinations(items, length))


def add_terms(target, source, scale=1):
    for key, value in source.items():
        target[key] += scale * value


def multiply_jets(a, b, limits):
    answer = defaultdict(Fraction)
    for i, p in a.items():
        for j, q in b.items():
            key = tuple(x + y for x, y in zip(i, j, strict=True))
            if all(x <= limit for x, limit in zip(key, limits, strict=True)):
                answer[key] += p * q
    return {key: value for key, value in answer.items() if value}


def profile_jet(n, points, limits, moments, mass_powers=None):
    """Return the product-profile expectation in z_i=point_i*(1+epsilon_i)."""
    order = len(points)
    zero = (0,) * order
    unit = {zero: Fraction(1)}
    powers = (0,) * order if mass_powers is None else mass_powers
    tags = tuple((1 << i, powers[i]) for i in range(order))

    @cache
    def z_for(mask):
        result = unit
        for i, base in enumerate(points):
            if mask & (1 << i):
                point = {zero: base}
                if limits[i] > 0:
                    exponent = tuple(int(j == i) for j in range(order))
                    point[exponent] = base
                result = multiply_jets(result, point, limits)
        return result

    @cache
    def coefficient(selected):
        result = defaultdict(Fraction)
        for keep in subsets(selected):
            mask = sum(group for group, _ in keep)
            sign = (-1) ** (len(selected) - len(keep))
            p = mean_power_product(tuple(power for _, power in keep), moments)
            add_terms(result, z_for(mask), sign * p)
        return {key: value for key, value in result.items() if value}

    @cache
    def recurse(size, groups):
        if size == 1:
            return unit
        result = defaultdict(Fraction, recurse(size - 1, groups))
        for selected in subsets(groups):
            if not selected:
                continue
            factor = coefficient(selected)
            if not factor:
                continue
            combined = (sum(mask for mask, _ in selected),
                        1 + sum(power for _, power in selected))
            other = tuple(group for group in groups if group not in selected)
            merged = tuple(sorted((*other, combined)))
            add_terms(result, multiply_jets(factor, recurse(size - 1, merged), limits))
        return {key: value for key, value in result.items() if value}

    return recurse(n, tags)


def mixed_sackin_b2(n, sackin_order, b2_order, moments):
    order = sackin_order + b2_order
    points = (Fraction(1),) * sackin_order + (Fraction(1, 2),) * b2_order
    target = (1,) * order
    return profile_jet(n, points, target, moments).get(target, 0)


def mean_leaf_depth_variance(n, moments):
    values = profile_jet(n, (Fraction(1),), (2,), moments)
    squares = values.get((1,), 0) + 2 * values.get((2,), 0)
    return Fraction(squares, n) - Fraction(mixed_sackin_b2(n, 2, 0, moments), n*n)


def comb_probability(n, moments):
    return prod(mean_power_product((power,), moments) for power in range(1, n - 1))


def b2_mean(n, moments):
    product = Fraction(1)
    result = Fraction(0)
    for k in range(1, n):
        result += comb(n - 1, k) * product
        if k < n - 1:
            product *= Fraction(mean_power_product((k,), moments), 2) - 1
    return result
