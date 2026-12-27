"""Balanced confidence networks for a fixed circular Gaussian distance model."""

from fractions import Fraction
from itertools import combinations
from math import hypot, inf, isfinite, sqrt
from random import Random


def circular_coordinates(distance):
    """Return (gap a, gap b) split weights in lexicographic order."""
    taxa = len(distance)
    if taxa < 3 or any(len(row) != taxa for row in distance):
        raise ValueError("at least three taxa and a square distance matrix are required")

    if any(row[i] != 0 or any(not isfinite(x) or x != distance[j][i]
                              for j, x in enumerate(row)) for i, row in enumerate(distance)):
        raise ValueError("distances must be finite, symmetric and zero on the diagonal")

    def at(i, j):
        return distance[i][j]

    for i, j in combinations(range(taxa), 2):
        im, jm = (i - 1) % taxa, (j - 1) % taxa
        yield (i, j), (at(i, j) + at(im, jm) - at(i, jm) - at(im, j)) / 2


def take_rank(n, alpha, rng):
    """Randomize between floor and ceiling, using an exact rational coin."""
    probability = Fraction(str(alpha))
    if not 0 < probability < 1:
        raise ValueError("alpha must be strictly between 0 and 1")
    wanted = n * (1 - probability)
    rank = wanted.numerator // wanted.denominator
    return rank + (rng.randrange(wanted.denominator) < wanted.numerator % wanted.denominator)


def contrasts(rows, precisions=None):
    """Weighted mean, total precision and observable contrast rows."""
    n = len(rows)
    dimension = len(rows[0]) if n else 0
    if n < 2 or not dimension or any(len(row) != dimension for row in rows):
        raise ValueError("at least two rows with the same nonzero dimension are required")
    if any(not isfinite(value) for row in rows for value in row):
        raise ValueError("all observations must be finite")
    if precisions is None:
        precisions = [1] * n
    if len(precisions) != n or any(not isfinite(w) or w <= 0 for w in precisions):
        raise ValueError("one finite positive precision per row is required")

    total_precision = precisions[0]
    center = list(rows[0])
    calibration = []
    for row, precision in zip(rows[1:], precisions[1:]):
        difference = [a - b for a, b in zip(center, row)]
        next_precision = total_precision + precision
        factor = sqrt(min(total_precision, precision) * (max(total_precision, precision) / next_precision))
        calibration.append([factor * d for d in difference])
        contribution = precision / next_precision
        center = [a - contribution * d for a, d in zip(center, difference)]
        total_precision = next_precision
        if not isfinite(total_precision) or not all(map(isfinite, center + calibration[-1])):
            raise ArithmeticError("precision or observation exceeds machine range")
    return center, total_precision, calibration


def _report(center, total, calibration, scales, alpha, rng):
    n = len(calibration) + 1
    k = take_rank(n, alpha, rng if rng is not None else Random())
    q = inf if k == n else 0.0 if k == 0 else sorted(calibration)[k - 1]
    box = []
    for x, a in zip(center, scales):
        if a == 0 or k == n:
            box.append((0.0, inf))
        else:
            radius = a * q / sqrt(total)
            box.append((max(0.0, x - radius), x + radius))
    return box, k, q


def confidence_intervals(rows, scales, *, precisions=None, alpha=Fraction(1, 20), rng=None):
    """Clipped intervals, randomized rank and critical value for fixed positive scales.

    An endpoint pair with lower > upper represents an empty interval.
    """
    center, total, z = contrasts(rows, precisions)
    if len(scales) != len(center) or any(not isfinite(a) or a <= 0 for a in scales):
        raise ValueError("one fixed finite positive scale per split is required")
    calibration = [max(abs(x) / a for x, a in zip(row, scales)) for row in z]
    return _report(center, total, calibration, scales, alpha, rng)


def grouped_intervals(rows, *, r=1, precisions=None, alpha=Fraction(1, 20), rng=None):
    """Balanced intervals with a numerator and r denominator contrasts per block.

    All rows enter the weighted mean. Only complete blocks enter calibration.
    The numerator in the first block is the unobserved estimation error.
    """
    center, total, z = contrasts(rows, precisions)
    if type(r) is not int or r < 1 or r >= len(rows):
        raise ValueError("r must be a positive integer smaller than the row count")

    def scales(start):
        return [hypot(*column) for column in zip(*z[start:start + r])]

    calibration = []
    for start in range(r + 1, len(z) - r + 1, r + 1):
        numerator = z[start - 1]
        calibration.append(max(abs(x) / a if a else 0.0
                               for x, a in zip(numerator, scales(start))))
    return _report(center, total, calibration, scales(0), alpha, rng)


def confidence_network(distances, scales=None, **options):
    """Decode equally ordered distances and return a dictionary of split intervals."""
    splits = [list(circular_coordinates(distance)) for distance in distances]
    if not splits:
        raise ValueError("provide a collection of distance matrices")
    keys = [split for split, _ in splits[0]]
    if any([split for split, _ in vector] != keys for vector in splits[1:]):
        raise ValueError("all matrices must have the same size and taxon order")
    rows = [[value for _, value in vector] for vector in splits]
    if scales is None:
        intervals, rank, critical = grouped_intervals(rows, **options)
    else:
        intervals, rank, critical = confidence_intervals(rows, scales, **options)
    return dict(zip(keys, intervals)), rank, critical
