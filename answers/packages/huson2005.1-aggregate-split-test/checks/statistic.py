"""Fixed-circle positive-square test and a compact weighted-tree confidence set."""
from math import erfc, exp, fsum, isfinite, lgamma, log, log1p, pi, sqrt
from statistics import NormalDist


def diagonals(n):
    return tuple((i, j) for i in range(n) for j in range(i + 2, n) if (i, j) != (0, n - 1))


def optimum(n, weights, *, maximize=True, required=(), forbidden=()):
    """Optimize retained weight over feasible triangulations. Return None if infeasible."""
    if n < 4 or set(weights) != set(diagonals(n)):
        raise ValueError("provide every nontrivial split of a circle with at least four taxa")
    required, forbidden = set(required), set(forbidden)
    if not required.union(forbidden) <= weights.keys():
        raise ValueError("constraints must be on internal diagonals")
    if required & forbidden:
        return None
    value = [[None] * n for _ in range(n)]
    pivot = [[None] * n for _ in range(n)]
    for i in range(n - 1):
        value[i][i + 1] = (0, 0)
    for width in range(2, n):
        for i in range(n - width):
            j = i + width
            if (i, j) in forbidden:
                continue
            cost = weights.get((i, j), 0)
            for k in range(i + 1, j):
                left, right = value[i][k], value[k][j]
                if left is None or right is None:
                    continue
                objective = (left[0] + right[0] + ((i, j) in required),
                             left[1] + right[1] + (cost if maximize else -cost))
                if value[i][j] is None or objective > value[i][j]:
                    value[i][j], pivot[i][j] = objective, k
    best = value[0][n - 1]
    if best is None or best[0] != len(required):
        return None

    support = []
    pending = [(0, n - 1)]
    while pending:
        i, j = pending.pop()
        k = pivot[i][j]
        if k is not None:
            if (i, j) in weights:
                support.append((i, j))
            pending.extend(((i, k), (k, j)))
    return (best[1] if maximize else -best[1]), tuple(sorted(support))


def positive_weights(scores):
    return {edge: max(0, y)**2 for edge, y in scores.items()}


def statistic(n, scores, *, reference_envelope=False):
    weights = positive_weights(scores)
    _, support = optimum(n, weights, maximize=not reference_envelope)
    kept = set(support)
    return sum(value for edge, value in weights.items() if edge not in kept), support


def mixture_tail(q, t):
    """Numerical evaluation of P(W_q > t), using chi-square tail recurrences."""
    if q < 0 or not isfinite(t):
        raise ValueError("provide a nonnegative dimension and a finite threshold")
    if t < 0:
        return 1.0
    if q == 0:
        return 0.0
    if t == 0:
        return 1.0 - 2.0**(-q)
    x = t / 2
    tail = [0.0, erfc(sqrt(x)), exp(-x)]
    for j in range(3, q + 1):
        shape = j / 2 - 1
        tail.append(tail[j - 2] + exp(shape * log(x) - x - lgamma(shape + 1)))
    base = lgamma(q + 1) - q * log(2)
    value = fsum(exp(base - lgamma(j + 1) - lgamma(q - j + 1)) * tail[j]
                 for j in range(1, q + 1))
    return min(value, 1.0)


def critical_value(q, alpha):
    if q < 1 or not 0 < alpha < 1 - 2.0**(-q):
        raise ValueError("alpha must be below the mass strictly above zero")
    lo, hi = 0.0, float(q)
    while mixture_tail(q, hi) > alpha:
        hi *= 2
    for _ in range(55):
        mid = (lo + hi) / 2
        if mixture_tail(q, mid) > alpha:
            lo = mid
        else:
            hi = mid
    return hi


def intervals(scores, width):
    if width < 0:
        raise ValueError("interval width must be nonnegative")
    return {edge: (max(0, y - width), max(0, y + width)) for edge, y in scores.items()}


def confidence_contains(n, scores, threshold, width, proposal):
    """Membership of a weighted tree, including candidates with zero branches."""
    if threshold < 0:
        return False
    if not proposal.keys() <= scores.keys() or any(x < 0 for x in proposal.values()):
        raise ValueError("nonnegative weights on known splits expected")
    bands = intervals(scores, width)
    required = {e for e, x in proposal.items() if x > 0}
    forbidden = {e for e, (lo, hi) in bands.items() if not lo <= proposal.get(e, 0) <= hi}
    weights = positive_weights(scores)
    result = optimum(n, weights, required=required, forbidden=forbidden)
    if result is None:
        return False
    kept = set(result[1])
    return sum(w for e, w in weights.items() if e not in kept) <= threshold


def confidence_cutoffs(n, gamma, eta):
    """Positive-square cutoff and within-tree normal half-width."""
    if n < 4 or not 0 < eta < 1:
        raise ValueError("provide at least four taxa and an interval error in (0,1)")
    s = n - 3
    q = (n - 2) * s // 2
    return critical_value(q, gamma), NormalDist().inv_cdf((1 + (1 - eta)**(1 / s)) / 2)


def simulated_pvalue(n, scores, null_draws, *, fast=False):
    """Null draws must be independent vectors from the true joint additive noise law."""
    observed = statistic(n, scores)[0]
    count = total = 1
    for draw in null_draws:
        if draw.keys() != scores.keys():
            raise ValueError("each noise vector must have exactly the observed coordinates")
        if fast:
            reference = sum(positive_weights(draw).values())
        else:
            reference = statistic(n, draw, reference_envelope=True)[0]
        total += 1
        count += observed <= reference
    return count / total


def illustrative_bounds(n, tau, alpha):
    """Finite Gaussian power bounds for a common signal. No network is allocated."""
    if n < 4 or not 0 < alpha < 0.5 or tau < 0:
        raise ValueError("provide n >= 4, a nonnegative shift, and alpha in (0,0.5)")
    s = n - 3
    m = n * s // 2
    q = m - s
    b = (sqrt(2 / pi) * m * min(1, tau)
         + s / 2 - (10 + 2 * sqrt(10)) * n - sqrt(5 * q * (1 - alpha) / (4 * alpha)))
    aggregate = 0.0
    if b > 0:
        aggregate = max(0, 1 - exp(-2.5 * (1 - log(2)) * n) - 7 * m / (7 * m + b*b))
    lam = -log1p(-alpha)
    pair_log = (log((1 + 20 / n) / 6) + 2 * (sqrt(6 * log(n)) * tau + log(lam + 1 / n)))
    return aggregate, exp(min(0, pair_log))
