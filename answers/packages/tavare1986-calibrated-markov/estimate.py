"""Calibrated node ages and joint delta-method standard errors from pattern counts."""

from fractions import Fraction
from math import isfinite, log, log1p, prod


def _inverse_determinant(table):
    size = len(table)
    work = [
        [Fraction(value) for value in row] + [Fraction(i == j) for j in range(size)]
        for i, row in enumerate(table)
    ]
    determinant = Fraction(1)
    for j in range(size):
        pivot = max(range(j, size), key=lambda i: abs(work[i][j]))
        if work[pivot][j] == 0:
            raise ValueError("singular pair frequency table")
        if pivot != j:
            work[pivot], work[j] = work[j], work[pivot]
            determinant = -determinant
        value = work[j][j]
        determinant *= value
        work[j] = [x / value for x in work[j]]
        for i in range(size):
            if i != j:
                scale = work[i][j]
                work[i] = [a - scale * b for a, b in zip(work[i], work[j])]
    if determinant < 0:
        raise ValueError("negative determinant of pair frequency table")
    return [row[size:] for row in work], determinant


def _log_fraction(value):
    if Fraction(1, 2) <= value <= 2:
        return log1p(float(value - 1))
    return log(value.numerator) - log(value.denominator)


def inverse_logdet(table):
    """Return the inverse and natural logarithm of the positive determinant."""
    inverse, determinant = _inverse_determinant(table)
    return [[float(value) for value in row] for row in inverse], _log_fraction(determinant)


def date_nodes(pattern_counts, node_pairs, calibrated_node, calibration_age):
    """Return (estimated ages, joint covariance) indexed by the input node keys.

    Site-pattern tuples use integers 0..3. Each internal node maps to a nonempty
    sequence of tip-index pairs having that node as their most recent common ancestor.
    The calibration age is fixed in the requested output units.
    """
    patterns = []
    counts = []
    for pattern, count in pattern_counts.items():
        if (not isinstance(count, int) or count < 0
                or any(not isinstance(x, int) or x not in range(4) for x in pattern)):
            raise ValueError("expected nonnegative integer counts and four-state patterns")
        if count:
            patterns.append(pattern)
            counts.append(count)
    n = sum(counts)
    if (n < 2 or not isfinite(calibration_age) or calibration_age <= 0
            or calibrated_node not in node_pairs):
        raise ValueError("need at least two sites and a positive node calibration")
    tips = len(patterns[0])
    if any(len(pattern) != tips for pattern in patterns):
        raise ValueError("all site patterns must have the same length")

    def pair_distance(a, b):
        if not (0 <= a < tips and 0 <= b < tips and a != b):
            raise ValueError("invalid pair of tip indices")
        table = [[0] * 4 for _ in range(4)]
        for p, c in zip(patterns, counts):
            table[p[a]][p[b]] += c
        inverse, determinant = _inverse_determinant(table)
        rows = [sum(row) for row in table]
        cols = [sum(col) for col in zip(*table)]
        margin_ratio = prod(rows + cols) / determinant ** 2
        distance = _log_fraction(margin_ratio) / 8
        gradient = [
            n * (-inverse[p[b]][p[a]] / 4
                 + (Fraction(1, rows[p[a]]) + Fraction(1, cols[p[b]])) / 8)
            for p in patterns
        ]
        return distance, gradient

    distances = {}
    gradients = {}
    for node, pairs in node_pairs.items():
        if not pairs:
            raise ValueError("each node needs at least one pair")
        total = 0.0
        grad = [0.0] * len(patterns)
        for a, b in pairs:
            d, g = pair_distance(a, b)
            total += d
            grad = [x + y for x, y in zip(grad, g)]
        distances[node] = total / len(pairs)
        gradients[node] = [x / len(pairs) for x in grad]

    base = distances[calibrated_node]
    if base <= 0:
        raise ValueError("calibrating distance is nonpositive")
    ages = {}
    influences = {}
    for node, d in distances.items():
        ratio = d / base
        ages[node] = calibration_age * ratio
        g = [calibration_age * (x - ratio * y) / base
             for x, y in zip(gradients[node], gradients[calibrated_node])]
        mean = sum(c * x for c, x in zip(counts, g)) / n
        influences[node] = [x - mean for x in g]
    cov = {(i, j): sum(c * x * y for c, x, y in zip(counts, gi, gj)) / (n * (n - 1))
           for i, gi in influences.items() for j, gj in influences.items()}
    return ages, cov
