"""Exact decisions for the posterior probability certificate in the paper."""

from fractions import Fraction
from math import lcm


def mark_threshold(proposed_weight, envelope):
    """Threshold to compare with the independence move's acceptance uniform."""
    if not 0 <= proposed_weight <= envelope or not envelope > 0:
        raise ValueError("Weight must be in a positive certified envelope")
    return Fraction(proposed_weight, envelope)


def record_independent_update(current_weight, proposed_weight, envelope, rng):
    """Return acceptance and mark bits using one exact rational uniform comparison."""
    if not 0 < current_weight <= envelope:
        raise ValueError("Current weight must be positive and within the envelope")
    mark = mark_threshold(proposed_weight, envelope)
    accept = min(Fraction(1), Fraction(proposed_weight, current_weight))
    scale = lcm(mark.denominator, accept.denominator)
    coin = Fraction(rng.randrange(scale), scale)
    return coin < accept, coin < mark


def envelope_proposal(prior_mass, bounds):
    """The optimized envelope and the resulting proposal group probabilities."""
    prior_mass = tuple(prior_mass)
    bounds = tuple(bounds)
    if (sum(prior_mass) != 1 or any(p <= 0 for p in prior_mass)
            or any(b < 0 for b in bounds)):
        raise ValueError("Expected positive prior probabilities and nonnegative bounds")
    weights = [p * b for p, b in zip(prior_mass, bounds, strict=True)]
    envelope = sum(weights)
    if envelope <= 0:
        raise ValueError("Expected a positive envelope")
    return envelope, [Fraction(weight, envelope) for weight in weights]


def radius_squared(mark_count, event_count, delta):
    """Checkpoint index and squared radius, with exact arithmetic."""
    if mark_count < 1 or event_count < 1 or not 0 < delta < 1:
        raise ValueError("Need a mark, a nonempty event family, and delta in (0, 1)")
    j = mark_count.bit_length() - 1
    m = 1 << j
    budget = Fraction(2 * event_count * (j + 1) * (j + 2), delta)
    b = ((budget.numerator - 1) // budget.denominator).bit_length()
    return m, Fraction(b, 2 * m)


def classify(estimate, marked_estimate, radius_sq, tolerance):
    """Certify accuracy or certify error for one event, else report inconclusive."""
    gap = abs(estimate - marked_estimate)
    room = tolerance - gap
    if room >= 0 and room**2 >= radius_sq:
        return "within tolerance"
    excess = gap - tolerance
    if excess > 0 and excess**2 > radius_sq:
        return "outside tolerance"
    return "inconclusive"
