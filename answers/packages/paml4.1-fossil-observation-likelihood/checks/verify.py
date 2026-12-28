"""Exact coarsened fossil probabilities and independent likelihood checks."""
from fractions import Fraction
from itertools import product
from math import exp, log
from random import Random

from fossil_clock import (Survey, deficit, dyadic_oldest_cells, gamma_limit,
                          maximize_scale, upper_limit)


def log_likelihood(surveys, scale):
    return sum(item.score(scale) for item in surveys)


def direct_likelihood(surveys, scale):
    result = 1.0
    for survey in surveys:
        t = survey.relative * scale
        if survey.interval is None:
            factor = exp(-survey.rate * max(t - survey.start, 0))
        else:
            a, b = survey.interval
            factor = 0 if t <= a else exp(-survey.rate * max(t - b, 0)) - exp(-survey.rate * (t - a))
        result *= factor
    return result


def exponential_increment_bounds(x, degree=18):
    term, low = Fraction(1), Fraction(0)
    for k in range(1, degree + 1):
        term *= x / k
        low += term
    tail_ratio = x / (degree + 1)
    assert 0 < tail_ratio < 1
    return low, low + term * tail_ratio / (1 - tail_ratio)


def conditioned_derivative_bounds(r, boundary, rate, lower, upper):
    def ratio(gap):
        a, b = exponential_increment_bounds(rate * gap)
        return rate / b, rate / a
    if r >= upper:
        a, b = -rate, -rate
    else:
        a, b = ratio(r - lower)
    c, d = ratio(r - boundary)
    return a - d, b - c


def checks():
    rand = Random(2007)
    bounds_checked = 0
    for _ in range(200):
        knots = [(Fraction(rand.randrange(11), 3), Fraction(rand.randrange(1, 10), 3))
                 for _ in range(rand.randrange(1, 9))]
        cutoff = Fraction(rand.randrange(1, 35), 7)
        x = upper_limit(cutoff, knots)
        assert deficit(x, knots) == cutoff
        assert deficit(x + Fraction(1, 10_000), knots) > cutoff
        assert deficit(x - Fraction(1, 10_000), knots) < cutoff
        bounds_checked += 1

    cases = 0
    for _ in range(80):
        surveys = []
        for i in range(4):
            a = rand.randrange(0, 10) / 3
            start = rand.randrange(4) / 3
            cell = None if i and rand.randrange(3) == 0 else (start + a, start + a + rand.randrange(1, 12) / 3)
            surveys.append(Survey(rand.choice((0.4, 0.5, 0.8, 1.0)), start, rand.randrange(1, 20) / 7, cell))
        low, high = maximize_scale(surveys)
        midpoint = (low + high) / 2
        assert abs(high - low) <= 1.01e-11
        assert abs(exp(log_likelihood(surveys, midpoint)) - direct_likelihood(surveys, midpoint)) < 1e-12
        value = direct_likelihood(surveys, midpoint)
        assert all(direct_likelihood(surveys, (high + 2) * j / 300) <= value + 1e-12 for j in range(301))
        cases += 1

    alpha = 0.05
    limit = gamma_limit(3, alpha) / log(2)
    worst = 0
    outcomes = 0
    shapes = (Fraction(1, 2), Fraction(3, 4), Fraction(1))
    for scale in range(4, 29, 4):
        for widths in ((1, 1, 1), (2, 3, 4), (4, 2, 3)):
            starts, multipliers = (1, 4, 3), (1, 2, 1)
            lists = [dyadic_oldest_cells(int(a * scale), b, w, width)
                     for a, b, w, width in zip(shapes, starts, multipliers, widths)]
            assert all(sum(p for _, p in cells) == 1 for cells in lists)
            failure = 0
            for sources in product(*lists):
                prob = Fraction(1)
                lower = 0
                knots = []
                for (cell, p), rel, base, weight in zip(sources, shapes, starts, multipliers):
                    prob *= p
                    if cell:
                        lower = max(lower, cell[0] / rel)
                    upper_age = cell[1] if cell else base
                    knots.append((upper_age / rel, weight * rel))
                assert lower <= scale
                if deficit(scale, knots) > limit:
                    failure += prob
                outcomes += 1
            assert failure <= alpha
            worst = max(worst, failure)

    s1 = (Fraction(1), Fraction(1), Fraction(1), Fraction(1001, 1000))
    s2 = (Fraction(0), Fraction(3, 100), Fraction(98, 100), Fraction(2))
    slopes = []
    for t in (Fraction(2001, 2000), Fraction(1001, 1000), Fraction(11, 10), Fraction(9, 5)):
        lo1, hi1 = conditioned_derivative_bounds(t, *s1)
        lo2, hi2 = conditioned_derivative_bounds(t, *s2)
        slopes.append((lo1 + 2 * lo2, hi1 + 2 * hi2))
    assert slopes[0][0] > 0 > slopes[1][1] and slopes[2][0] > 0 > slopes[3][1]
    print(f"{cases} likelihood maximizers, {bounds_checked} exact upper-limit inversions")
    print(f"{outcomes} exact coarsened survey outcomes, max noncoverage {float(worst):.8f}")
    print("Presence-conditioned slopes:", tuple(round(float((lo + hi) / 2), 4) for lo, hi in slopes))


if __name__ == "__main__":
    checks()
