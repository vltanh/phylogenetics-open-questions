"""Exact paired minimum-deep-coalescence gaps and focal-triple calibration."""

from collections import Counter
from fractions import Fraction
from itertools import permutations, product
from math import comb, prod
from random import Random


def gap_counts(banks, allowed):
    """Histogram for uniform independent indices in nonempty banks of loss rows."""
    if not banks or any(not bank for bank in banks):
        raise ValueError("Each locus needs at least one loss row")
    width = len(banks[0][0])
    if not allowed or any(type(j) is not int or not 0 <= j < width for j in allowed):
        raise ValueError("The allowed candidate set must be nonempty and valid")
    if any(len(row) != width for bank in banks for row in bank):
        raise ValueError("Loss rows must use the same ordered candidates")
    if any(type(v) is not int for bank in banks for row in bank for v in row):
        raise ValueError("Scores must be integers")
    totals = Counter({(0,) * width: 1})
    for bank in banks:
        local = Counter(tuple(score - row[0] for score in row) for row in bank)
        updated = Counter()
        for total, count in totals.items():
            for score, multiplicity in local.items():
                shifted = tuple(a + b for a, b in zip(total, score))
                updated[shifted] += count * multiplicity
        totals = updated
    gaps = Counter()
    for total, count in totals.items():
        gaps[min(total[j] for j in allowed) - min(total)] += count
    return gaps


def triple_distribution(rows):
    """Row j holds the multiplicity of each saved genealogy topology at locus j."""
    if not rows or any(len(row) != 3 or any(type(x) is not int or x < 0 for x in row)
                       or sum(row) == 0 for row in rows):
        raise ValueError("Each locus must report three nonnegative counts of positive sum")
    totals = Counter({(0, 0): 1})
    for zero, one, two in rows:
        updated = Counter()
        for (n0, n1), count in totals.items():
            if zero:
                updated[n0 + 1, n1] += count * zero
            if one:
                updated[n0, n1 + 1] += count * one
            if two:
                updated[n0, n1] += count * two
        totals = updated
    gaps = Counter()
    for (n0, n1), count in totals.items():
        n2 = len(rows) - n0 - n1
        gaps[max(0, n1 - n0, n2 - n0)] += count
    return gaps


def triple_mean(rows):
    hist = triple_distribution(rows)
    return Fraction(sum(gap * count for gap, count in hist.items()), sum(hist.values()))


def reference_rows(rows):
    return tuple(tuple(sorted(set(permutations(row)))) for row in rows)


def triple_exact_p(rows, statistic=triple_mean):
    observed = statistic(rows)
    reference = reference_rows(rows)
    exceedances = sum(statistic(draw) >= observed for draw in product(*reference))
    return Fraction(exceedances, prod(map(len, reference)))


def triple_mc_p(rows, replicates, rng=None, statistic=triple_mean):
    if type(replicates) is not int or replicates < 1:
        raise ValueError("At least one reference draw is required")
    if rng is None:
        rng = Random()
    observed = statistic(rows)
    reference = reference_rows(rows)
    exceedances = 1
    for _ in range(replicates):
        draw = tuple(rng.choice(orbit) for orbit in reference)
        exceedances += statistic(draw) >= observed
    return Fraction(exceedances, replicates + 1)


def marginal_tail(weights, observed):
    """Sharp bound for arbitrary conditional rows with this draw histogram."""
    if (not weights or any(type(y) is not int or not isinstance(n, (int, Fraction))
                           or n < 0 for y, n in weights.items()) or sum(weights.values()) <= 0):
        raise ValueError("Use nonnegative rational masses on integer rewards")
    if not isinstance(observed, (int, Fraction)):
        raise ValueError("Use an exact observed mean")
    total = sum(weights.values())
    return min([Fraction(1)] + [
        sum(n * max(y-c, 0) for y, n in weights.items()) /
        (total * (Fraction(observed)-c)) for c in weights if c < observed
    ])


def posterior_mean_p(rows, *, balanced=False):
    """Independent marginal draws with null retention at least one third.

    Select balanced only if each alternative probability is at most one third.
    """
    observed = triple_mean(rows)
    loci = len(rows)
    if balanced:
        weights = triple_distribution([(1, 1, 1)] * loci)
    else:
        weights = {d: comb(loci, d) * 2**d for d in range(loci+1)}
    return marginal_tail(weights, observed)
