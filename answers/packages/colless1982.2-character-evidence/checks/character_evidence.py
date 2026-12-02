"""Exact likelihood-ratio bounds for the exchangeable copying-block model."""

from fractions import Fraction
from itertools import combinations
from math import comb


def quartet_probabilities(pendant, internal):
    """Probabilities of specified matching and mismatching 2/2 patterns."""
    r, s = Fraction(pendant), Fraction(internal)
    if not (0 < r < 1 and 0 < s < 1):
        raise ValueError("Both edge correlations must be in (0, 1)")
    wrong = (1 - r**2) ** 2 / 16
    return wrong + r**2 * (1 - s) / 4, wrong


def profile_endpoints(m):
    """Yield (number of blocks, same-block pair fraction) endpoints."""
    pairs = comb(m, 2)
    for k in range(1, m + 1):
        q, v = divmod(m, k)
        yield k, Fraction((k - v) * comb(q, 2) + v * comb(q + 1, 2), pairs)
        yield k, Fraction(comb(m - k + 1, 2), pairs)


def candidate_ratios(points, a, b, c, m):
    """Evaluate single profiles and the pairs meeting the pairwise constraint."""
    ap, bp = [Fraction(1)], [Fraction(1)]
    for _ in range(m):
        ap.append(ap[-1] * a)
        bp.append(bp[-1] * b)

    points = tuple(points)
    for k, z in points:
        if z == c:
            yield ap[k] / bp[k]
    for (k, z), (h, u) in combinations(points, 2):
        if z == u or not (min(z, u) <= c <= max(z, u)):
            continue
        t = (c - z) / (u - z)
        yield ((1 - t) * ap[k] + t * ap[h]) / ((1 - t) * bp[k] + t * bp[h])


def likelihood_interval(m, a, b, correlation):
    """Return the sharp lower and upper weak-character likelihood ratios."""
    a, b, c = Fraction(a), Fraction(b), Fraction(correlation)
    if m < 2 or not (0 < b < a < 1 and 0 <= c <= 1):
        raise ValueError("Need m >= 2, 0 < b < a < 1, and correlation in [0, 1]")
    values = candidate_ratios(profile_endpoints(m), a, b, c, m)
    low = high = next(values)
    for value in values:
        low = min(low, value)
        high = max(high, value)
    return low, high


def compare_with_complex_character(interval, opposing_ratio, prior_odds=1):
    """Give the strict preference common to all laws, or report sensitivity."""
    lower, upper = interval
    opposing_ratio, prior_odds = Fraction(opposing_ratio), Fraction(prior_odds)
    if opposing_ratio <= 0 or prior_odds <= 0:
        raise ValueError("Both the opposing ratio and the prior odds must be positive")
    threshold = opposing_ratio / prior_odds
    if lower > threshold:
        return "robust A"
    if upper < threshold:
        return "robust B"
    return "no strict common choice"
