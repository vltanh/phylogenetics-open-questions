"""Balanced confidence networks for a fixed circular Gaussian distance model."""

from fractions import Fraction
from itertools import combinations
from math import isfinite, sqrt
from random import Random


def circular_coordinates(distance):
    """Return (gap a, gap b) split weights in lexicographic order."""
    taxa = len(distance)
    if taxa < 3 or any(len(row) != taxa for row in distance):
        raise ValueError("at least three taxa and a square distance matrix are required")

    def at(i, j):
        if i == j:
            return 0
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


def confidence_intervals(rows, scales, *, precisions=None, alpha=Fraction(1, 20), rng=None):
    """Return clipped intervals, the randomized rank, and its critical value.

    Every row supplies an estimate of the same split-weight vector. Scales
    are fixed positive numbers. Precisions are known relative weights.
    A clipped endpoint pair with lower > upper represents an empty interval.
    """
    if rng is None:
        rng = Random()
    n = len(rows)
    dimension = len(scales)
    if n < 2 or not dimension or any(len(row) != dimension for row in rows):
        raise ValueError("at least two rows with the same nonzero dimension are required")
    if any(not isfinite(a) or a <= 0 for a in scales):
        raise ValueError("scales must be finite and positive")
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
        factor = sqrt(total_precision * precision / next_precision)
        calibration.append(factor * max(abs(d) / a for d, a in zip(difference, scales)))
        contribution = precision / next_precision
        center = [a - contribution * d for a, d in zip(center, difference)]
        total_precision = next_precision

    rank = take_rank(n, alpha, rng)
    if rank == n:
        critical = float("inf")
    elif rank == 0:
        critical = 0.0
    else:
        critical = sorted(calibration)[rank - 1]
    radius = critical / sqrt(total_precision)
    intervals = [(max(0.0, w - radius * a), w + radius * a) for w, a in zip(center, scales)]
    return intervals, rank, critical


def confidence_network(distances, scales, **options):
    """Decode equally ordered distances and return a dictionary of split intervals."""
    splits = [list(circular_coordinates(distance)) for distance in distances]
    if not splits:
        raise ValueError("provide a collection of distance matrices")
    keys = [split for split, _ in splits[0]]
    if any([split for split, _ in vector] != keys for vector in splits[1:]):
        raise ValueError("all matrices must have the same size and taxon order")
    intervals, rank, critical = confidence_intervals(
        [[value for _, value in vector] for vector in splits], scales, **options
    )
    return dict(zip(keys, intervals)), rank, critical
