"""Exact finite-category discordance and exposure calculations."""

from collections import defaultdict
from fractions import Fraction as F


def identified_interval(observed, ordinary, exchange, max_paralogy, max_error):
    """Sharp one-stratum interval for exchange among correctly assigned loci."""
    increases = defaultdict(F)
    value = slope = F(0)
    clean = 1 - max_paralogy
    for p, a, b in zip(observed, ordinary, exchange):
        intercept = clean*a - p
        gradient = clean*(b-a)
        value += max(F(0), intercept)
        if intercept > 0 or (intercept == 0 and gradient > 0):
            slope += gradient
        if gradient:
            crossing = -intercept/gradient
            if 0 < crossing < 1:
                increases[crossing] += abs(gradient)
    left = F(0)
    feasible_lower = feasible_upper = None
    for right in sorted(increases.keys() | {F(1)}):
        new_value = value + slope*(right-left)
        lo, hi = left, right
        if value > max_error and new_value > max_error:
            lo = hi = None
        elif value > max_error:
            lo = left + (max_error-value)/slope
        elif new_value > max_error:
            hi = left + (max_error-value)/slope
        if lo is not None:
            feasible_lower = lo if feasible_lower is None else min(feasible_lower, lo)
            feasible_upper = hi if feasible_upper is None else max(feasible_upper, hi)
        left, value = right, new_value
        slope += increases[right]
    return None if feasible_lower is None else (feasible_lower, feasible_upper)


def witness(observed, ordinary, exchange, max_paralogy, gamma):
    """Return exact origin/true/call masses with minimal miscall mass at gamma."""
    n = len(observed)
    baseline = tuple((1-max_paralogy)*(1-gamma)*x for x in ordinary)
    transferred = tuple((1-max_paralogy)*gamma*x for x in exchange)
    mandatory = tuple(a+b for a, b in zip(baseline, transferred))
    truth = [max(p, c) for p, c in zip(observed, mandatory)]
    excess = sum(truth)-1
    for i in range(n):
        draw = min(excess, truth[i]-mandatory[i])
        truth[i] -= draw
        excess -= draw
    assert excess == 0
    coupling = [[F(0)]*n for _ in range(n)]
    for i in range(n):
        coupling[i][i] = min(truth[i], observed[i])
    need = [observed[i]-coupling[i][i] for i in range(n)]
    for i in range(n):
        remaining = truth[i]-coupling[i][i]
        for j in range(n):
            if i != j and remaining and need[j]:
                sent = min(remaining, need[j])
                coupling[i][j] = sent
                remaining -= sent
                need[j] -= sent
        assert remaining == 0
    assert all(x == 0 for x in need)
    origin_truth = [baseline, transferred, tuple(x-y for x, y in zip(truth, mandatory))]
    return tuple(tuple(tuple(value * margin[i] / truth[i] if truth[i] else F(0)
                             for value in coupling[i])
                       for i in range(n))
                 for margin in origin_truth)


def exposure_probabilities(a, b, c, p, z, count):
    """Return observed category laws at exposure indices 0 through count-1."""
    return [tuple((1-p)*(z**j*x+(1-z**j)*y)+p*v
                  for x, y, v in zip(a, b, c)) for j in range(count)]


def exposure_decay(observed):
    """Recover the one-interval survival probability or diagnose model lack of fit."""
    if len(observed) < 3:
        raise ValueError("three exposure distributions are needed")
    increments = [tuple(y-x for x, y in zip(a, b))
                  for a, b in zip(observed, observed[1:])]
    first = increments[0]
    if not any(first):
        if any(any(step) for step in increments):
            raise ValueError("zero initial increment followed by a nonzero increment")
        return None
    index = max(range(len(first)), key=lambda i: abs(first[i]))
    z = increments[1][index]/first[index]
    if not 0 < z < 1 or any(tuple(z*x for x in before) != after
                            for before, after in zip(increments, increments[1:])):
        raise ValueError("the increments do not have a common decay in (0, 1)")
    return z


def exposure_interval(frequencies, radius):
    """Safe survival interval from three frequencies each accurate to radius."""
    first = frequencies[1]-frequencies[0]
    second = frequencies[2]-frequencies[1]
    if first < 0:
        first, second = -first, -second
    err = 2*radius
    if first <= err:
        return F(0), F(1)
    lower = max(F(0), (second-err)/(first+err))
    upper = min(F(1), (second+err)/(first-err))
    return (lower, upper) if lower <= upper else None
