"""Distance confidence intervals and weighted four-point tests for bounded independent sites."""
from collections import defaultdict
from fractions import Fraction
from itertools import combinations
from math import isfinite, log, sqrt


def hamming(sites):
    """Compute per-pair mismatch proportions with a common denominator."""
    counts = None
    n = 0
    length = 0
    for site in sites:
        if counts is None:
            n = len(site)
            if n < 2:
                raise ValueError("at least two taxa are required")
            counts = [[0] * n for _ in range(n)]
        if len(site) != n or any(x is None for x in site):
            raise ValueError("every site must give an observed state for each taxon")
        for i, j in combinations(range(n), 2):
            counts[i][j] += site[i] != site[j]
            counts[j][i] = counts[i][j]
        length += 1
    if not length:
        raise ValueError("empty alignment")
    return tuple(tuple(Fraction(v, length) for v in row) for row in counts), length


def radius(length, alpha, capacity=1):
    if length <= 0 or not 0 < alpha < 1 or capacity < 1 or not isfinite(capacity):
        raise ValueError("positive length, error in (0,1), and finite capacity at least one required")
    return sqrt((log(2) + log(capacity) - log(alpha)) / (2 * length))


def coefficients(matrix, order):
    """Include every pair of gaps, with labels given by positions in the order."""
    n = len(order)
    if n < 3 or sorted(order) != list(range(len(matrix))):
        raise ValueError("the order must permute the taxon indices")
    result = {}
    for i, j in combinations(range(n), 2):
        a, b, u, v = order[i], order[j], order[i - 1], order[j - 1]
        result[i, j] = (matrix[a][b] + matrix[u][v] - matrix[a][v] - matrix[u][b]) / 2
    return result


def circular_intervals(matrix, order, length, alpha):
    """Weight interpretation requires a population distance represented by this order."""
    width = 2 * radius(length, alpha, len(order)**2)
    return {key: (max(0, x - width), max(0, x + width))
            for key, x in coefficients(matrix, order).items()}


def quartet_gap(matrix, quartet):
    """Use the best orientation. Symmetric pair distances make the load orientation-free."""
    a, b, c, d = quartet
    if len(set(quartet)) != 4 or min(quartet) < 0 or max(quartet) >= len(matrix):
        raise ValueError("quartets must contain distinct taxon indices")
    values = sorted((matrix[a][b] + matrix[c][d],
                     matrix[a][c] + matrix[b][d],
                     matrix[a][d] + matrix[b][c]))
    return values[2] - values[1]


def normalize(weights):
    weights = tuple(map(Fraction, weights))
    total = sum(weights)
    if total <= 0 or min(weights) < 0:
        raise ValueError("weights must be nonnegative with positive sum")
    return tuple(x / total for x in weights)


def pair_loads(panel, weights):
    """Normalized incidences on unordered pairs. The reference loads must be fixed in advance."""
    result = defaultdict(Fraction)
    for q, weight in zip(panel, normalize(weights), strict=True):
        if len(q) != 4 or len(set(q)) != 4:
            raise ValueError("quartets must contain distinct taxon indices")
        for e in combinations(sorted(q), 2):
            result[e] += weight / 6
    return dict(result)


def panel_test(matrix, length, alpha, panel, weights, prior, capacity=1):
    """Allow a data-dependent feasible witness for a predetermined prior and capacity."""
    n = len(matrix)
    if (any(len(row) != n for row in matrix)
            or any(matrix[i][j] != matrix[j][i] for i, j in combinations(range(n), 2))):
        raise ValueError("a symmetric pair matrix is required")
    panel, weights = tuple(panel), normalize(weights)
    cap = Fraction(capacity)
    if (sum(prior.values()) != 1 or any(w < 0 for w in prior.values())
            or any(not 0 <= i < j < n for i, j in prior)):
        raise ValueError("provide nonnegative pair weights of total one")
    if any(v > cap * prior.get(e, 0) for e, v in pair_loads(panel, weights).items()):
        raise ValueError("the selected witness violates a fixed pair capacity")
    threshold = 6 * radius(length, alpha, cap)
    score = sum(w * quartet_gap(matrix, q) for w, q in zip(weights, panel, strict=True))
    return score, threshold, score > threshold
