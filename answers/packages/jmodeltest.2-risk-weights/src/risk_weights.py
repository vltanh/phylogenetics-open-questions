"""Recover exact class masses and compute regret-constrained action weights."""

from fractions import Fraction as Q
from math import exp, fsum, isfinite, log


def risks(distances, weights):
    return tuple(sum(distance * mass for distance, mass in zip(row, weights))
                 for row in distances)


def solve(rows, rhs):
    """Solve a nonsingular square system by exact Gaussian elimination."""
    table = [list(map(Q, row)) + [Q(value)] for row, value in zip(rows, rhs)]
    for j in range(len(table)):
        position = next((i for i in range(j, len(table)) if table[i][j]), None)
        if position is None:
            raise ValueError("The centered risks do not identify these masses")
        table[j], table[position] = table[position], table[j]
        pivot = table[j][j]
        table[j] = [value / pivot for value in table[j]]
        for i, row in enumerate(table):
            if i != j and row[j]:
                coefficient = row[j]
                table[i] = [a - coefficient * b for a, b in zip(row, table[j])]
    return tuple(row[-1] for row in table)


def recover_class_masses(distances, scores):
    """Recover class masses from exact rational Euclidean distances and score differences."""
    size = len(scores)
    if not size or len(distances) != size or any(len(row) != size for row in distances):
        raise ValueError("One score and one square distance matrix are required")
    d = tuple(tuple(map(Q, row)) for row in distances)
    if any(d[i][i] or min(d[i]) < 0 for i in range(size)):
        raise ValueError("Distances must be nonnegative with zero diagonal")
    if any(d[i][j] != d[j][i] or (d[i][j] == 0 and d[i] != d[j])
           for i in range(size) for j in range(i)):
        raise ValueError("Distances must be symmetric and have matching duplicate rows")
    groups = {}
    for i, row in enumerate(d):
        groups.setdefault(row, []).append(i)
    classes = tuple(tuple(group) for group in groups.values())
    if any(scores[i] != scores[group[0]] for group in classes for i in group):
        raise ValueError("Equal fitted vectors must have equal exact scores")
    reps = tuple(group[0] for group in classes)
    base = reps[0]
    rows = [(1,) * len(reps)]
    rhs = [1]
    for i in reps[1:]:
        rows.append(tuple(d[i][j] - d[base][j] for j in reps))
        rhs.append(scores[i] - scores[base])
    mass = solve(rows, rhs)
    if min(mass) < 0:
        raise ValueError("Scores and distances are inconsistent with exact probability masses")
    return classes, mass


def summary_bounds(classes, masses, feature):
    """Sharp lower and upper averages over probability masses within each class."""
    return tuple(sum(p * extremum(feature[i] for i in group) for group, p in zip(classes, masses))
                 for extremum in (min, max))


def conditional_summary_bounds(classes, masses, feature):
    """Sharp conditional means when None marks a model lacking the feature."""
    positive = [(group, p) for group, p in zip(classes, masses)
                if p > 0 and any(feature[i] is not None for i in group)]
    if not positive:
        raise ValueError("No compatible weights can give the feature positive mass")

    def bound(extremum, reverse):
        compulsory = []
        optional = []
        for group, p in positive:
            fitted = [feature[i] for i in group if feature[i] is not None]
            dest = compulsory if len(fitted) == len(group) else optional
            dest.append((extremum(fitted), p))
        choices = []
        numerator = sum(value * p for value, p in compulsory)
        denominator = sum(p for _, p in compulsory)
        if denominator:
            choices.append(numerator / denominator)
        for value, p in sorted(optional, reverse=reverse):
            numerator += value * p
            denominator += p
            choices.append(numerator / denominator)
        return extremum(choices)

    return bound(min, False), bound(max, True)


def action_weights(scores, reference, remaining_regret):
    """KL projection retaining at most the requested fraction of reference regret."""
    if not scores or len(scores) != len(reference):
        raise ValueError("Each score needs a reference mass")
    if any(not isfinite(r) for r in scores) or any(not isfinite(m) or m <= 0 for m in reference):
        raise ValueError("Scores must be finite and reference masses positive and finite")
    if not 0 <= remaining_regret <= 1:
        raise ValueError("The remaining-regret fraction must lie in [0, 1]")
    def normalize(values):
        largest = max(values)
        weights = [exp(v - largest) for v in values]
        total = fsum(weights)
        return tuple(w / total for w in weights)

    log_reference = tuple(map(log, reference))
    base = normalize(log_reference)
    lowest, highest = min(scores), max(scores)
    if lowest == highest or remaining_regret == 1:
        return tuple(base)
    if remaining_regret == 0:
        return normalize([m if score == lowest else float("-inf")
                          for m, score in zip(log_reference, scores)])

    span = highest - lowest
    if isfinite(span):
        gaps = [(r - lowest) / span for r in scores]
    else:
        gaps = [(r / 2 - lowest / 2) / (highest / 2 - lowest / 2) for r in scores]
    limit = remaining_regret * fsum(p * gap for p, gap in zip(base, gaps))

    def weights_at(beta):
        q = normalize([m - beta * gap for m, gap in zip(log_reference, gaps)])
        return q, fsum(p * gap for p, gap in zip(q, gaps))

    lo, hi = 0.0, 1.0
    best, regret = weights_at(hi)
    while regret > limit:
        lo, hi = hi, 2.0 * hi
        if not isfinite(hi):
            raise ArithmeticError("Target regret requires more than floating-point precision")
        best, regret = weights_at(hi)
    for _ in range(60):
        mid = lo + (hi - lo) / 2.0
        weights, regret = weights_at(mid)
        if regret <= limit:
            hi, best = mid, weights
        else:
            lo = mid
    return best
