"""Absolute-age scoring on the ranked paired-leg chart."""

from fractions import Fraction
from functools import cache
from math import comb, factorial, isfinite, log, sqrt

if __package__:
    from .prior import graph_from_history, marking_multiplicity
else:
    from prior import graph_from_history, marking_multiplicity


def sample(d, t):
    if any(type(n) is not int or n < 0 for n in (d, t)) or d + t == 0:
        raise ValueError("expected a nonempty labelled sample")


def normalizer(d, t, weights):
    """Sum integrated age weights over marked histories using exact arithmetic."""
    sample(d, t)
    v = tuple(map(Fraction, weights))
    if len(v) != t + 1 or any(x < 0 for x in v):
        raise ValueError("expected a nonnegative weight at each count from 0 through t")

    @cache
    def visit(i, j, h):
        if (i, j) == (1, 0):
            return v[h] / factorial(d + t + 2*h - 1)
        total = Fraction(0)
        if i >= 2:
            total += comb(i, 2) * visit(i-1, j, h)
        if j >= 2:
            total += comb(j, 2) * visit(i, j-1, h)
        if j:
            total += j * visit(i+2, j-1, h+1)
        return total

    return visit(d, t, 0)


def height_log_density(d, t, history, ages, rate, weights, *, unmarked=False):
    """Log density of absolute event ages, optionally summed over donor marks."""
    sample(d, t)
    if len(ages) != len(history) or not isfinite(rate) or rate <= 0:
        raise ValueError("expected one age per event and a positive rate")
    if any(not isfinite(age) or age <= prev for prev, age in zip([0, *ages], ages)):
        raise ValueError("ages must be positive, finite and strictly increasing")
    graph = graph_from_history(d, t, history)
    h = sum(tag == 'H' for tag, _ in history)
    v = tuple(map(Fraction, weights))
    z = normalizer(d, t, v)
    if not z:
        raise ValueError("zero prior mass on legal histories")
    if not v[h]:
        return float('-inf')
    mass = v[h] / z
    if unmarked:
        mass *= marking_multiplicity(graph)
    return (log(mass.numerator) - log(mass.denominator)
            + len(ages) * log(rate) - rate * sum(ages))


def beast_weights(d, t):
    """Experimental count factor of AlloppNetworkPrior, evaluated in floating point."""
    sample(d, t)
    if not d:
        raise ValueError("the BEAST count factor needs a positive diploid count")
    return [(7 * sqrt(d)) ** (-h) for h in range(t+1)]
