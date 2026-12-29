"""Exact inference and conditional testing for two-taxon Poisson mismatches."""

from bisect import bisect_right
from fractions import Fraction
from itertools import accumulate, combinations
from math import factorial, lcm, prod
from random import Random


def products(profiles):
    return [tuple(p[a] * p[b] for p in profiles)
            for a, b in combinations(range(len(profiles[0])), 2)]


def normalize(values):
    total = sum(values)
    if total <= 0:
        raise ValueError("expected a strictly positive total mass")
    return tuple(value / total for value in values)


def mismatch_probabilities(profiles, weights):
    if not profiles or len(profiles) != len(weights) or len(profiles[0]) < 2:
        raise ValueError("expected one profile for each weight and at least two states")
    return normalize([sum(a * b for a, b in zip(row, weights))
                      for row in products(profiles)])


def recover_weights(profiles, probabilities):
    """Solve Mv = p exactly on arbitrary full-rank rational profiles, then normalize."""
    dimension = len(profiles)
    matrix = [[Fraction(value) for value in row] + [Fraction(rhs)]
              for row, rhs in zip(products(profiles), probabilities, strict=True)]
    for col in range(dimension):
        pivot = next((row for row in range(col, len(matrix)) if matrix[row][col]), None)
        if pivot is None:
            raise ValueError("profile product matrix lacks full column rank")
        matrix[pivot], matrix[col] = matrix[col], matrix[pivot]
        scale = matrix[col][col]
        matrix[col] = [value / scale for value in matrix[col]]
        for row, values in enumerate(matrix):
            if row != col and values[col]:
                factor = values[col]
                matrix[row] = [value - factor * p for value, p in zip(values, matrix[col])]
    if any(row[-1] for row in matrix[dimension:]):
        raise ValueError("the given pair law is outside the profile product span")
    weights = normalize([row[-1] for row in matrix[:dimension]])
    if any(weight < 0 for weight in weights):
        raise ValueError("the recovered weights lie outside the simplex")
    return weights


def compositions(total, categories):
    if categories == 1:
        yield (total,)
        return
    for count in range(total + 1):
        for tail in compositions(total - count, categories - 1):
            yield (count,) + tail


def deviance_order(counts, null):
    """Exp(deviance / 2), represented as an exact rational to retain ties."""
    total = sum(counts)
    return prod((Fraction(count, total) / probability) ** count
                for count, probability in zip(counts, null, strict=True) if count)


def multinomial_mass(counts, null):
    total = sum(counts)
    ways = factorial(total) // prod(factorial(count) for count in counts)
    return ways * prod(probability ** count for count, probability in zip(counts, null, strict=True))


def validate_test(counts, null):
    if (not null or len(null) != len(counts) or sum(null) != 1
            or any(p <= 0 for p in null)
            or any(not isinstance(count, int) or count < 0 for count in counts)):
        raise ValueError("expected nonnegative integer counts and a positive rational simplex null")


def exact_tail_probability(counts, null):
    """Enumerate the saturated-deviance upper tail for small mismatch samples."""
    validate_test(counts, null)
    statistic = deviance_order(counts, null)
    return sum(multinomial_mass(candidate, null)
               for candidate in compositions(sum(counts), len(counts))
               if deviance_order(candidate, null) >= statistic)


def monte_carlo_tail_probability(counts, null, simulations, seed=None):
    """Use exact rational multinomial draws and the inclusive simulated rank."""
    validate_test(counts, null)
    if simulations < 1:
        raise ValueError("at least one simulation is required")
    total = sum(counts)
    statistic = deviance_order(counts, null)
    denominator = lcm(*(p.denominator for p in null))
    upper = list(accumulate(p.numerator * (denominator // p.denominator) for p in null))
    rng = Random(seed)
    exceedances = 1  # Include the observed statistic, with ties counted against rejection.
    for _ in range(simulations):
        simulation = [0] * len(null)
        for _ in range(total):
            category = bisect_right(upper, rng.randrange(denominator))
            simulation[category] += 1
        exceedances += deviance_order(simulation, null) >= statistic
    return Fraction(exceedances, simulations + 1)
