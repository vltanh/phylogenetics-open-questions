"""Fixed-circle positive-square test and a compact weighted-tree confidence set."""
from math import erfc, exp, fsum, lgamma, log, sqrt


def diagonals(n):
    return tuple((i, j) for i in range(n) for j in range(i + 2, n) if (i, j) != (0, n - 1))


def optimum(n, weights, *, maximize=True):
    """Return the optimum retained weight and one attaining triangulation."""
    if n < 4 or set(weights) != set(diagonals(n)):
        raise ValueError("provide every nontrivial split of a circle with at least four taxa")
    select = max if maximize else min
    value = [[0] * n for _ in range(n)]
    pivot = [[None] * n for _ in range(n)]
    for width in range(2, n):
        for i in range(n - width):
            j = i + width
            k = select(range(i + 1, j), key=lambda k: value[i][k] + value[k][j])
            pivot[i][j] = k
            value[i][j] = weights.get((i, j), 0) + value[i][k] + value[k][j]

    support = []
    pending = [(0, n - 1)]
    while pending:
        i, j = pending.pop()
        k = pivot[i][j]
        if k is not None:
            if (i, j) in weights:
                support.append((i, j))
            pending.extend(((i, k), (k, j)))
    return value[0][n - 1], tuple(sorted(support))


def positive_weights(scores):
    return {edge: max(0, y)**2 for edge, y in scores.items()}


def statistic(n, scores, *, reference_envelope=False):
    weights = positive_weights(scores)
    _, support = optimum(n, weights, maximize=not reference_envelope)
    kept = set(support)
    return sum(value for edge, value in weights.items() if edge not in kept), support


def mixture_tail(q, t):
    """Numerical evaluation of P(W_q > t), using chi-square tail recurrences."""
    if q < 1:
        raise ValueError("q must be positive")
    if t < 0:
        return 1.0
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
    if not 0 < alpha < 1 - 2.0**(-q):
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
