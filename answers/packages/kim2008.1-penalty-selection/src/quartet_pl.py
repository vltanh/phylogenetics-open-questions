"""Reference JC quartet fitting and independent holdout comparison."""

from collections import Counter
from dataclasses import dataclass
from itertools import combinations, product
from math import fsum, inf, isclose, log, log1p, sqrt

SPLITS = ((0, 1, 2, 3), (0, 2, 1, 3), (0, 3, 1, 2))
ALPHABET = tuple(product(range(4), repeat=4))
MAX_CHANGE = 0.75


def canonical(pattern):
    labels = {}
    return tuple(labels.setdefault(state, len(labels)) for state in pattern)


def quartet_probability(split, change, pattern):
    """Numeric type follows the changes, including Fraction for exact checks."""
    a, b, c, d = split

    def entry(e, ancestral, observed):
        return 1 - change[e] if ancestral == observed else change[e] / 3

    left = [entry(a, s, pattern[a]) * entry(b, s, pattern[b]) for s in range(4)]
    right = [entry(c, s, pattern[c]) * entry(d, s, pattern[d]) for s in range(4)]
    mix = 4 * change[4] / 3
    return ((1 - mix) * sum(x * y for x, y in zip(left, right)) / 4
            + mix * sum(left) * sum(right) / 16)


def log_probability(q):
    return log(q) if q > 0 else -inf


def squared_distance(a, b):
    return sum((x - y) ** 2 for x, y in zip(a, b))


def mean_vector(weights, vectors):
    return tuple(sum(w * value for w, value in zip(weights, column))
                 for column in zip(*vectors))


def objective(logs, weights, vectors, eta):
    center = mean_vector(weights, vectors)
    return (sum(w * val for w, val in zip(weights, logs))
            - eta * sum(w * squared_distance(row, center) for w, row in zip(weights, vectors)))


@dataclass(frozen=True)
class Fit:
    split: tuple
    eta: float
    weights: tuple
    vectors: tuple
    joint_grid_value: float
    objective_value: float
    optimum_upper: float

    def predictive(self, floor):
        if not 0 < floor < 1:
            raise ValueError("The predictive floor weight must be strictly between zero and one")
        return {pattern: floor / len(ALPHABET) + (1 - floor) * fsum(
            w * quartet_probability(self.split, vec, pattern)
            for w, vec in zip(self.weights, self.vectors)) for pattern in ALPHABET}


def grid_error_bound(subdivisions, eta, branches=5):
    h = MAX_CHANGE / subdivisions
    penalty_error = 0 if eta == inf else eta * (MAX_CHANGE * h + h * h / 4)
    return branches * (log1p(4 * h) + penalty_error)


def fit_grid(training_counts, etas, subdivisions, splits=SPLITS):
    """Returns one fit per eta. Scores use mean log likelihood and scalar variance."""
    if not isinstance(subdivisions, int) or subdivisions < 1:
        raise ValueError("Use a positive integer grid size")
    if not etas or any(not eta >= 0 for eta in etas):
        raise ValueError("Penalty values must be nonnegative")
    if not splits or any(t not in SPLITS for t in splits):
        raise ValueError("Use a nonempty set of the three quartet splits")
    counts = Counter()
    for pattern, count in training_counts.items():
        if len(pattern) != 4 or any(not 0 <= x < 4 for x in pattern) or count < 0:
            raise ValueError("Counts must be nonnegative and indexed by quartet patterns")
        if count:
            counts[canonical(pattern)] += count
    n = sum(counts.values())
    if not n:
        raise ValueError("At least one training pattern is needed")
    weights = tuple(count / n for count in counts.values())
    points = tuple(product((MAX_CHANGE * i / subdivisions for i in range(subdivisions + 1)), repeat=5))
    by_eta = {eta: [] for eta in etas}
    interior = tuple(eta for eta in by_eta if 0 < eta < inf)
    for split in splits:
        logs = tuple(tuple(log_probability(quartet_probability(split, p, x)) for p in points)
                     for x in counts)
        if inf in by_eta:
            best, idx = max((sum(w * row[j] for w, row in zip(weights, logs)), j)
                            for j in range(len(points)))
            by_eta[inf].append((split, (points[idx],) * len(logs), best, best))
        if 0 in by_eta:
            site_winners = tuple(max((s, j) for j, s in enumerate(row)) for row in logs)
            vectors = tuple(points[j] for _, j in site_winners)
            best = sum(w * s for w, (s, _) in zip(weights, site_winners))
            by_eta[0].append((split, vectors, best, best))
        best_by_eta = {eta: (-inf, ()) for eta in interior}
        if interior:
            for center in points:
                distance = tuple(squared_distance(center, p) for p in points)
                for eta in interior:
                    penalty = tuple(eta * x for x in distance)
                    winners = tuple(max((v - cost, j) for j, (v, cost) in enumerate(zip(row, penalty)))
                                    for row in logs)
                    score = sum(w * v for w, (v, j) in zip(weights, winners))
                    if score > best_by_eta[eta][0]:
                        best_by_eta[eta] = score, tuple(j for _, j in winners)
        for eta, (best, indices) in best_by_eta.items():
            vectors = tuple(points[j] for j in indices)
            value = objective(tuple(row[j] for row, j in zip(logs, indices)), weights, vectors, eta)
            by_eta[eta].append((split, vectors, best, value))
    result = []
    for eta in etas:
        fits = by_eta[eta]
        split, vectors, grid_value, value = max(fits, key=lambda fit: fit[-1])
        upper = max(fit[2] for fit in fits) + grid_error_bound(subdivisions, eta)
        result.append(Fit(split, eta, weights, vectors, grid_value, value, upper))
    return tuple(result)


@dataclass(frozen=True)
class Comparison:
    left: int
    right: int
    difference: float
    radius: float


def compare_holdout(predictors, test_counts, alpha, floor, alphabet_size=len(ALPHABET)):
    """Paired sample-variance and Hoeffding intervals for fixed predictors."""
    n = sum(test_counts.values())
    if n < 2 or not 0 < alpha < 1 or not 0 < floor < 1 or not predictors:
        raise ValueError("Supply predictors, two test draws, and valid alpha and floor")
    if any(v < 0 for v in test_counts.values()):
        raise ValueError("Holdout counts must be nonnegative")
    if any(q.keys() != predictors[0].keys() or len(q) != alphabet_size
           or not test_counts.keys() <= q.keys()
           or not isclose(fsum(q.values()), 1, abs_tol=1e-12)
           or not all(floor / alphabet_size <= v <= 1 for v in q.values())
           for q in predictors):
        raise ValueError("Predictors must share a normalized alphabet and satisfy the probability floor")
    positive = tuple((x, v) for x, v in test_counts.items() if v > 0)
    bound = log(alphabet_size / floor)
    losses = tuple(tuple(-log(q[x]) for x, _ in positive) for q in predictors)
    size = len(predictors)
    pairs = size * (size - 1) // 2
    suppressed = set()
    intervals = []
    for a, b in combinations(range(size), 2):
        diff = [u - v for u, v in zip(losses[a], losses[b])]
        avg = fsum(c * d for (_, c), d in zip(positive, diff)) / n
        var = fsum(c * (d - avg) ** 2 for (_, c), d in zip(positive, diff)) / (n - 1)
        h = bound * sqrt(2 * log(4 * pairs / alpha) / n)
        log_term = log(8 * pairs / alpha)
        e = sqrt(2 * var * log_term / n) + 14 * bound * log_term / (3 * (n - 1))
        radius = min(h, e)
        if predictors[a] == predictors[b]:
            radius = 0.0
        if avg > radius:
            suppressed.add(a)
        if avg < -radius:
            suppressed.add(b)
        intervals.append(Comparison(a, b, avg, radius))
    return tuple(i for i in range(size) if i not in suppressed), tuple(intervals)


def select_penalty(fits, test_counts, alpha, floor):
    retained, intervals = compare_holdout(tuple(fit.predictive(floor) for fit in fits),
                                           test_counts, alpha, floor)
    selected = max(retained, key=lambda i: fits[i].eta)
    return selected, retained, intervals


def split_character(split, pattern):
    a, b, c, d = split
    return (-1) ** ((pattern[a] & 1) + (pattern[b] & 1)
                    + ((pattern[c] >> 1) & 1) + ((pattern[d] >> 1) & 1))


def fourier_scores(distribution):
    return tuple(sum(p * split_character(split, pattern) for pattern, p in distribution.items())
                 for split in SPLITS)


def certified_split(counts, alpha):
    if not 0 < alpha < 1:
        raise ValueError("The error level must lie strictly between zero and one")
    n = sum(counts.values())
    if not n:
        raise ValueError("At least one pattern is needed")
    m = [v / n for v in fourier_scores(counts)]
    best = max(range(3), key=m.__getitem__)
    radius = sqrt(2 * log(6 / alpha) / n)
    gap_lower = m[best] - max(m[j] for j in range(3) if j != best) - 2 * radius
    return (SPLITS[best], gap_lower) if gap_lower > 0 else (None, 0.0)
