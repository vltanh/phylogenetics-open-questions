"""Exact finite-category discordance and exposure calculations."""

from collections import defaultdict
from fractions import Fraction as F


def rational(x):
    if isinstance(x, float):
        raise ValueError("use exact rational inputs")
    return F(x)


def probability(x):
    x = rational(x)
    if not 0 <= x <= 1:
        raise ValueError("probability outside the unit interval")
    return x


def law(row):
    row = tuple(map(probability, row))
    if sum(row) != 1:
        raise ValueError("probability mass must sum to one")
    return row


def same_support(*rows):
    rows = tuple(map(law, rows))
    if len(set(map(len, rows))) != 1:
        raise ValueError("different category counts")
    return rows


def identified_interval(observed, ordinary, exchange, max_paralogy, max_error):
    """Sharp one-stratum interval for exchange among correctly assigned loci."""
    observed, ordinary, exchange = same_support(observed, ordinary, exchange)
    max_paralogy, max_error = probability(max_paralogy), rational(max_error)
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
    observed, ordinary, exchange = same_support(observed, ordinary, exchange)
    max_paralogy, gamma = map(probability, (max_paralogy, gamma))
    n = len(observed)
    baseline = tuple((1-max_paralogy)*(1-gamma)*x for x in ordinary)
    transferred = tuple((1-max_paralogy)*gamma*x for x in exchange)
    mandatory = tuple(a+b for a, b in zip(baseline, transferred))
    surplus = tuple(max(F(0), k-p) for p, k in zip(observed, mandatory))
    deficit = tuple(max(F(0), p-k) for p, k in zip(observed, mandatory))
    weights = tuple(x/sum(deficit) for x in deficit) if any(deficit) else observed
    diagonal = tuple(p-sum(surplus)*w for p, w in zip(observed, weights))
    coupling = tuple(tuple((diagonal[i] if i == j else F(0)) + surplus[i]*weights[j]
                           for j in range(n)) for i in range(n))
    truth = tuple(map(sum, coupling))
    origin_truth = [baseline, transferred, tuple(x-y for x, y in zip(truth, mandatory))]
    return tuple(tuple(tuple(value * margin[i] / truth[i] if truth[i] else F(0)
                             for value in coupling[i])
                       for i in range(n))
                 for margin in origin_truth)


def exposure_probabilities(a, b, c, p, z, count):
    """Return observed category laws at exposure indices 0 through count-1."""
    a, b, c = same_support(a, b, c)
    p, z = map(probability, (p, z))
    if not isinstance(count, int) or count < 0:
        raise ValueError('count must be a nonnegative integer')
    return [tuple((1-p)*(z**j*x+(1-z**j)*y)+p*v
                  for x, y, v in zip(a, b, c)) for j in range(count)]


def exposure_decay(observed):
    """Recover the one-interval survival probability or diagnose model lack of fit."""
    if len(observed) < 3:
        raise ValueError("three exposure distributions are needed")
    observed = same_support(*observed)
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
    law(x + d/(1-z) for x, d in zip(observed[0], first))
    return z


def exposure_interval(frequencies, radius):
    """Safe survival interval from three frequencies each accurate to radius."""
    frequencies = tuple(map(probability, frequencies))
    radius = rational(radius)
    if len(frequencies) != 3 or radius < 0:
        raise ValueError('need three frequencies and a nonnegative radius')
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
