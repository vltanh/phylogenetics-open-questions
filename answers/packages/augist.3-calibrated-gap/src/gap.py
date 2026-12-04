"""Exact paired minimum-deep-coalescence gaps and focal-triple calibration."""

from collections import Counter
from fractions import Fraction
from itertools import permutations, product
from math import prod
from random import Random


def gap_counts(banks, allowed):
    """Histogram for uniform independent indices in nonempty banks of loss rows."""
    if not banks or any(not bank for bank in banks):
        raise ValueError("Each locus needs at least one loss row")
    width = len(banks[0][0])
    if not allowed or any(not 0 <= j < width for j in allowed):
        raise ValueError("The allowed candidate set must be nonempty and valid")
    if any(len(row) != width for bank in banks for row in bank):
        raise ValueError("Loss rows must use the same ordered candidates")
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
    if not rows or any(len(row) != 3 or min(row) < 0 or sum(row) == 0 for row in rows):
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
    if replicates < 1:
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
