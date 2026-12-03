"""Exact rational primitives for an audited quartet-guided local search."""
from dataclasses import dataclass
from fractions import Fraction as F
from math import prod


def quartet_weights(pair_distances, epsilon):
    """Positive split weights computed from six already cached distances."""
    epsilon = F(epsilon)

    def d(a, b):
        return pair_distances[tuple(sorted((a, b)))]

    scores = (d(0, 1)+d(2, 3), d(0, 2)+d(1, 3), d(0, 3)+d(1, 2))
    baseline = min(scores)
    importance = [F(1, 1 + s-baseline) for s in scores]
    return tuple(epsilon/3 + (1-epsilon)*v/sum(importance) for v in importance)


def jitter_density(ray, length, target_ray, target_length, radius, weights):
    """Density of jitter on three rays, with a frozen weighted negative reflection."""
    direct = int(ray == target_ray and abs(length-target_length) < radius)
    reflected = weights[target_ray] if length+target_length < radius else 0
    return F(direct+reflected, 2*radius)


def mh_probability(old_score, new_score, forward, reverse, beta):
    return min(F(1), (new_score/old_score)**beta * reverse/forward)


def prefix_mh(old_score, new_prior, cached_factors, factors, forward, reverse, beta, draw):
    """Decide exactly as full MH. Return the decision and new factor count."""
    threshold = draw * old_score**beta * forward
    prefix = new_prior * prod(cached_factors)
    if reverse == 0:
        return False, 0
    if prefix**beta*reverse < threshold:
        return False, 0
    for count, factor in enumerate(factors, 1):
        prefix *= factor()
        if prefix**beta*reverse < threshold:
            return False, count
    return True, len(factors)


def menu_risk(size, witnesses, trials, epsilon):
    """Worst chance to miss witnesses under forced uniform exploration."""
    if trials > size-witnesses:
        return F(0)
    return prod(1-epsilon*F(witnesses, size-j) for j in range(trials))


def audit_budget(size, witnesses, risk, epsilon):
    """First number of distinct proposals sufficient for the given risk."""
    lower = F(1)
    for checked in range(size-witnesses+1):
        if lower <= risk:
            return checked
        lower *= 1-epsilon*F(witnesses, size-checked)
    return size-witnesses+1

@dataclass(frozen=True)
class AuditResult:
    winner: object
    evaluated: int
    excluded: int
    miss_bound: F | None


def audit_menu(menu, threshold, upper, evaluate, rank, epsilon, risk, rng, witnesses=1):
    """Audit a frozen menu after exact upper-bound screening, drawing without replacement."""
    undecided = [move for move in menu if upper(move) > threshold]
    size = len(undecided)
    excluded = len(menu) - size
    if size == 0:
        return AuditResult(None, 0, excluded, F(0))
    epsilon = F(epsilon)
    witnessed_alternative = min(witnesses, size)
    budget = audit_budget(size, witnessed_alternative, risk, epsilon)
    for count in range(1, budget+1):
        if rng.randrange(epsilon.denominator) < epsilon.numerator:
            index = rng.randrange(len(undecided))
        else:
            index = min(range(len(undecided)), key=lambda i: rank(undecided[i]))
        move = undecided.pop(index)
        if evaluate(move) > threshold:
            return AuditResult(move, count, excluded, None)
    return AuditResult(None, budget, excluded, menu_risk(size, witnessed_alternative, budget, epsilon))
