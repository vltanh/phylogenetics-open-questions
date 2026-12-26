"""Certify negative complexity and a strict contraction gap with rational bounds."""

from fractions import Fraction as Q
from math import comb


def log_unit_interval(x, terms=24):
    """Bound log(x) on [1, 2] by the positive atanh series."""
    assert 1 <= x <= 2
    y = (x - 1) / (x + 1)
    result = 2 * sum(y ** (2 * n + 1) / (2 * n + 1) for n in range(terms))
    remainder = 2 * y ** (2 * terms + 1) / ((2 * terms + 1) * (1 - y * y))
    return result, result + remainder


LOG_TWO = log_unit_interval(Q(2))


def log_interval(x):
    assert x > 0
    if x < 1:
        lower, upper = log_interval(1 / x)
        return -upper, -lower
    scale = 0
    while x > 2:
        x /= 2
        scale += 1
    lower, upper = log_unit_interval(x)
    return lower + scale * LOG_TWO[0], upper + scale * LOG_TWO[1]


def entropy_interval(x):
    """Bound x log(x) - x + 1."""
    if x == 0:
        return Q(1), Q(1)
    return tuple(x * endpoint - x + 1 for endpoint in log_interval(x))


def complexity_interval(q, k, lam, p, amplitude):
    """Complexity (20) for the exactly consistent rare-one-color trial."""
    d = k + 1
    base = -p / (1 - p)

    def weighted_terms(n, overlap):
        lower = upper = Q(0)
        for j in range(n + 1):
            prob = comb(n, j) * p ** j * (1 - p) ** (n - j)
            left, right = entropy_interval(overlap(j))
            lower += prob * left
            upper += prob * right
        return lower, upper

    def edge(j):
        return 1 + lam * (q - 1) * amplitude ** 2 * base ** (2 - j)

    def vertex(j):
        emission = lam * amplitude
        first = (1 + emission * (q - 1)) ** j * (1 + emission * (q - 1) * base) ** (d - j)
        other = (1 - emission) ** j * (1 - emission * base) ** (d - j)
        return (first + (q - 1) * other) / q

    edge_low, edge_high = weighted_terms(2, edge)
    star_low, star_high = weighted_terms(d, vertex)
    return d * edge_low / 2 - star_high, d * edge_high / 2 - star_low


def curvature_discriminant(q, k, lam):
    offset = (1 - lam) / q
    return (1 - 2 * offset - k * lam) ** 2 - 4 * (k - 1) * offset * (1 - offset)


# The last two columns are 1000 times the negativity and nonreconstruction eigenvalues.
ROWS = (
    (5, 3, 531, 532), (5, 4, 456, 457), (5, 5, 407, 408),
    (6, 2, 658, 659), (6, 3, 525, 526), (6, 4, 451, 452),
    (7, 2, 653, 654), (7, 3, 520, 521),
    (8, 2, 650, 651), (8, 3, 516, 517),
    (9, 2, 646, 647), (10, 2, 643, 644), (11, 2, 641, 642), (12, 2, 638, 639),
)


def main():
    lower, upper = complexity_interval(5, 2, Q(2, 3), Q(1, 1000), Q(199, 200))
    assert Q(-30, 10 ** 9) < lower <= upper < Q(-28, 10 ** 9)
    assert 0 < Q(2, 3) < Q(67, 100)
    assert 2 * Q(67, 100) ** 2 < 1
    assert curvature_discriminant(5, 2, Q(67, 100)) < 0
    for q, k, sign, bound in ROWS:
        sign, bound = Q(sign, 1000), Q(bound, 1000)
        assert 0 < sign < bound and k * bound ** 2 < 1
        assert curvature_discriminant(q, k, bound) < 0
        _, upper = complexity_interval(q, k, sign, Q(1, 10 ** 6), Q(9999, 10000))
        assert upper < 0, (q, k, float(upper))
    print("Exact intervals certify the five-state witness and the tabulated reversals")


if __name__ == "__main__":
    main()
