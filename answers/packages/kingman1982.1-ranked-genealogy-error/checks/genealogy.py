"""Finite-sample errors for an exchangeable genealogy, with geometric holding times."""

from fractions import Fraction
from itertools import product
from math import comb, exp, expm1, log, log1p, prod, sqrt


def wf_stages(population, sample):
    """Yield (binary, exit, rounded Kingman exit) in ascending lineage count."""
    if (
        not isinstance(population, int)
        or not isinstance(sample, int)
        or not 2 <= sample <= population
    ):
        raise ValueError("require integer 2 <= sample <= population")
    survival = Fraction(1)
    pair_survival = Fraction(population - 1, population)
    for b in range(2, sample + 1):
        pairs = comb(b, 2)
        binary = Fraction(pairs, population) * survival
        survival *= Fraction(population - b + 1, population)
        yield binary, 1 - survival, 1 - pair_survival**pairs


def wf_error(population, sample):
    """Exact rational total variation for the pair-matched, duration-rounded Kingman law."""
    if (
        not isinstance(population, int)
        or not isinstance(sample, int)
        or not 2 <= sample <= population
    ):
        raise ValueError("require integer 2 <= sample <= population")
    survival = Fraction(1)
    binary_tree = Fraction(1)
    for b in range(2, sample + 1):
        binary = Fraction(comb(b, 2), population) * survival
        survival *= Fraction(population - b + 1, population)
        binary_tree *= binary / (1 - survival)
    return 1 - binary_tree


def wf_error_float(population, sample):
    """Linear-time floating-point calculation using logarithmic collision probabilities."""
    if not 2 <= sample <= population:
        raise ValueError("require 2 <= sample <= population")
    log_survival = log_binary_tree = 0.0
    for b in range(2, sample + 1):
        # Accumulate the no-collision probability before the exit calculation.
        binary = comb(b, 2) / population * exp(log_survival)
        log_survival += log1p(-(b - 1) / population)
        ratio = min(1.0, binary / (-expm1(log_survival)))
        if ratio == 0:
            return 1.0
        log_binary_tree += log(ratio)
    return -expm1(log_binary_tree)


def floor_attained(stages):
    """Exact when inputs are rational: whether the timed and shape-only TV errors agree."""
    data = tuple(stages)
    if any(not 0 <= a <= q <= 1 or not 0 < q or not 0 < p < 1 for a, q, p in data):
        raise ValueError("require valid finite-stage probabilities")
    if any(a == 0 for a, _, _ in data):
        return True
    return all(p <= q for a, q, p in data) and prod(a for a, q, p in data) <= prod(
        p for a, q, p in data
    )


def affinity(stages):
    """Hellinger affinity of the full, duration-rounded laws."""
    value = 1.0
    for a, q, p in stages:
        if not 0 <= a <= q <= 1 or not 0 < q or not 0 < p < 1:
            raise ValueError("require valid finite-stage probabilities")
        # Rationalization avoids subtracting a number close to one.
        root = sqrt((1 - q) * (1 - p))
        value *= sqrt(a * p) * (1 + root) / (q + p - q * p)
    return value


def tv_bounds(stages, lengths):
    """Rational TV interval from a box of finite geometric waiting times."""
    stages = tuple(stages)
    lengths = tuple(lengths)
    if len(lengths) != len(stages) or any(
        not isinstance(k, int) or k < 1 for k in lengths
    ):
        raise ValueError("one positive integer cutoff per stage is required")
    if any(not 0 <= a <= q <= 1 or q == 0 or not 0 < p < 1 for a, q, p in stages):
        raise ValueError("invalid stage probabilities")
    overlap = 0
    for waits in product(*(range(k) for k in lengths)):
        x = prod(a * (1 - q) ** w for (a, q, p), w in zip(stages, waits))
        y = prod(p * (1 - p) ** w for (a, q, p), w in zip(stages, waits))
        overlap += min(x, y)
    R = prod(a / q for a, q, p in stages)
    tail_x = R * (1 - prod(1 - (1 - q) ** k for (a, q, p), k in zip(stages, lengths)))
    tail_y = 1 - prod(1 - (1 - p) ** k for (a, q, p), k in zip(stages, lengths))
    return 1 - overlap - min(tail_x, tail_y), 1 - overlap
