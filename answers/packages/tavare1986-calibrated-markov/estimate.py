"""Calibrated node ages and joint delta-method standard errors from pattern counts."""

from math import log


def inverse_logdet(table):
    size = len(table)
    work = [row[:] + [int(i == j) for j in range(size)] for i, row in enumerate(table)]
    sign = 1
    logdet = 0.0
    for j in range(size):
        pivot = max(range(j, size), key=lambda i: abs(work[i][j]))
        if work[pivot][j] == 0:
            raise ValueError("singular pair frequency table")
        if pivot != j:
            work[pivot], work[j] = work[j], work[pivot]
            sign = -sign
        value = work[j][j]
        sign *= 1 if value > 0 else -1
        logdet += log(abs(value))
        work[j] = [x / value for x in work[j]]
        for i in range(size):
            if i != j:
                scale = work[i][j]
                work[i] = [a - scale * b for a, b in zip(work[i], work[j])]
    if sign < 0:
        raise ValueError("negative determinant of pair frequency table")
    return [row[size:] for row in work], logdet


def date_nodes(pattern_counts, node_pairs, calibrated_node, calibration_age):
    """Return (estimated ages, joint covariance) indexed by the input node keys.

    Site-pattern tuples use integers 0..3. Each internal node maps to a nonempty
    sequence of tip-index pairs having that node as their common ancestor.
    The calibration age is fixed in the requested output units.
    """
    patterns = []
    counts = []
    for pattern, count in pattern_counts.items():
        if not isinstance(count, int) or count < 0 or any(x not in range(4) for x in pattern):
            raise ValueError("expected nonnegative integer counts and four-state patterns")
        if count:
            patterns.append(pattern)
            counts.append(count)
    n = sum(counts)
    if n < 2 or calibration_age <= 0 or calibrated_node not in node_pairs:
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
        table = [[v / n for v in row] for row in table]
        inverse, logdet = inverse_logdet(table)
        rows = [sum(row) for row in table]
        cols = [sum(col) for col in zip(*table)]
        distance = -logdet / 4 + sum(log(x) for x in rows + cols) / 8
        gradient = [-inverse[p[b]][p[a]] / 4 + (1 / rows[p[a]] + 1 / cols[p[b]]) / 8
                    for p in patterns]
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
