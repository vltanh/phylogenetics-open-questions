"""Likelihood, exact sufficient tests, and the moment-coordinate update."""

from fractions import Fraction
from math import log, prod, sqrt

CHOR_B = (14, 3, 2, 1)


def folded(v):
    a, b, c, d, e = v
    x, y = a * b, c * d
    u, w = (1 + x) * (1 + y), (1 - x) * (1 - y)
    p, q = e * (a + b) * (c + d), e * (a - b) * (c - d)
    return ((u + p) / 8, (u - p) / 8, (w + q) / 8, (w - q) / 8)


def likelihood(v, counts=CHOR_B):
    return prod(p**n for p, n in zip(folded(v), counts, strict=True))


def moments(v):
    a, b, c, d, e = v
    x, y = a * b, c * d
    t = e * (a + b) * (c + d) / ((1 + x) * (1 + y))
    h = e * (a - b) * (c - d) / ((1 - x) * (1 - y))
    return (x, y, t, h)


def optima(counts):
    q0, q12, q13, q23 = counts
    plus, minus = q0 + q12, q13 + q23
    x = Fraction(plus - minus, plus + minus)
    return x, x, Fraction(q0 - q12, plus), Fraction(q13 - q23, minus)


def product_factor(value, plus, minus):
    return (1 + value)**plus * (1 - value)**minus


def check_regime(counts):
    """Return the exact optimum and barrier ratio if the four tests pass."""
    q0, q12, q13, q23 = counts
    if min(counts) < 1 or not all(isinstance(n, int) for n in counts):
        raise ValueError("Expected strictly positive integer counts")
    n = sum(counts)
    x, _, t, h = optima(counts)
    if not (Fraction(1, 2) < x < Fraction(9, 10) and 0 < h < t < Fraction(3, 4)):
        raise ValueError("Outside the certified moment regime")
    g = product_factor(x, q0 + q12, q13 + q23)
    j = product_factor(t, q0, q12)
    k = product_factor(h, q13, q23)
    diagonal = Fraction(q0 + q13 - q12 - q23, n)
    test_values = (
        product_factor(Fraction(1, 2), q0 + q12, q13 + q23) / g,
        product_factor(Fraction(9, 10), q0 + q12, q13 + q23) / g,
        product_factor(Fraction(3, 4), q0, q12) / j,
        product_factor(diagonal, q0 + q13, q12 + q23) / (j * k),
    )
    barrier = 1 / k
    if any(value >= barrier for value in test_values):
        raise ValueError("At least one strict barrier test failed")
    return g * g * j * k / 8**n, barrier


def recover(obs, allocation, sign):
    """Inverse chart for an admissible observation and signed allocation."""
    x, y, t, h = obs
    ratio = h / t

    def pair(product, imbalance):
        d2 = (4 * product * imbalance**2 * (1 - product)**2 /
              ((1 + product)**2 - imbalance**2 * (1 - product)**2))
        total = sqrt(4 * product + d2)
        difference = sign * sqrt(d2)
        return (total + difference) / 2, (total - difference) / 2

    a, b = pair(x, ratio**allocation)
    c, d = pair(y, ratio**(1 - allocation))
    e = t * (1 + x) * (1 + y) / ((a + b) * (c + d))
    return a, b, c, d, e


def chart_update(v, weight, counts=CHOR_B):
    """Damped fitting inside the certified strict superlevel."""
    if not 0 < weight <= 1:
        raise ValueError("Expected a weight in (0, 1]")
    maximum, barrier = check_regime(counts)
    if not likelihood(v, counts) > maximum * barrier:
        raise ValueError("Start must be strictly above the certified barrier")
    a, b, _, _, _ = v
    x, y, t, h = moments(v)
    u = abs(a - b) * (1 + x) / ((a + b) * (1 - x))
    allocation = min(1.0, max(0.0, log(u) / log(h / t)))
    updated = tuple((1 - weight) * value + weight * target
                    for value, target in zip((x, y, t, h), optima(counts), strict=True))
    return recover(updated, allocation, 1 if a > b else -1)


def projected_step(v, counts=CHOR_B):
    """One exact projected product-likelihood step at the conservative bound."""
    n = sum(counts)
    p = folded(v)
    columns = []
    for i in range(5):
        lo = folded(v[:i] + (Fraction(0),) + v[i + 1:])
        hi = folded(v[:i] + (Fraction(1),) + v[i + 1:])
        columns.append(tuple(b - a for a, b in zip(lo, hi, strict=True)))
    jac = tuple(zip(*columns, strict=True))
    grad = [0] * 5
    for k, count in enumerate(counts):
        coefficient = count * prod(p[j]**(c - int(j == k)) for j, c in enumerate(counts))
        for i in range(5):
            grad[i] += coefficient * jac[k][i]
    step = Fraction(1, 5 * n * n)
    return tuple(min(Fraction(1), max(Fraction(0), x + step * g)) for x, g in zip(v, grad, strict=True))
