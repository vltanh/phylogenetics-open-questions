"""Rational lower bounds for the whole-string structural EM surrogate gain."""
from fractions import Fraction as F
from functools import cache


@cache
def log_interval(x):
    """Enclose log of a positive rational in a fixed dyadic interval."""
    if x <= 0:
        raise ValueError("log interval requires a positive number")
    shifts = 0
    y = x
    while y < 1:
        shifts -= 1
        y *= 2
    while y >= 2:
        shifts += 1
        y /= 2

    def atanh_series(value):
        z = (value - 1) / (value + 1)
        power = z
        total = 0
        steps = 36
        for i in range(steps):
            total += 2 * power / (2 * i + 1)
            power *= z*z
        return total, total + 2 * power / ((2 * steps + 1) * (1 - z*z))

    lo, hi = atanh_series(y)
    twolo, twohi = atanh_series(F(2))
    if shifts < 0:
        lo += shifts * twohi
        hi += shifts * twolo
    else:
        lo += shifts * twolo
        hi += shifts * twohi
    scale = 2**96
    return F((lo * scale) // 1, scale), F(-((-hi * scale) // 1), scale)


def positive_cost_upper(x):
    return -log_interval(x)[0]


def length_cost(beta, zero, min_letter):
    return positive_cost_upper(1 - beta), positive_cost_upper(zero), positive_cost_upper(beta * min_letter)


def tail_bound(tree, cutoffs, rho, decays, constant, coefficients):
    """Stationary weighted union bound for omission from a node-length box."""
    mean = rho / (1 - rho)
    total = 0
    for forbidden, cutoff in cutoffs.items():
        share = constant
        for endpoint, coeff in coefficients.items():
            path = tree.path(endpoint, forbidden)
            corr = 1
            for a, b in zip(path, path[1:]):
                corr *= decays[tuple(sorted((a, b)))]
            share += coeff * (mean + (cutoff + 1) * corr)
        total += rho**(cutoff + 1) * share
    return total


def length_reward(tree, constant, coefficients):
    root = next(iter(tree.spaces))
    mass = sum(tree.marginal(root).values())
    return constant * mass + sum(
        coeff * sum(length * weight for length, weight in tree.marginal(v).items())
        for v, coeff in coefficients.items()
    )


def lower_gain(tree, added, removed, cutoffs, rho, decays, min_letter, refinement=None, root_change=None):
    """Unnormalized lower score for directed edge changes and an optional prior change."""
    value = 0
    costs = {}
    constant = 0
    for edges, sign in ((added, 1), (removed, -1)):
        for (u, v), (kernel, beta, zero) in edges.items():
            for (x, y), weight in tree.paired(u, v).items():
                lo, hi = log_interval(kernel(x, y))
                value += weight * (lo if sign == 1 else -hi)
            if sign == 1:
                c, a, b = length_cost(beta, zero, min_letter)
                constant += c
                costs[u] = costs.get(u, 0) + a
                costs[v] = costs.get(v, 0) + b
    if root_change is not None:
        v, old_prior, new_prior, new_ratio = root_change
        for word, weight in tree.marginal(v).items():
            value += weight * (log_interval(new_prior(word))[0] - log_interval(old_prior(word))[1])
        constant += positive_cost_upper(1-new_ratio)
        costs[v] = costs.get(v, 0) + positive_cost_upper(new_ratio*min_letter)
    omitted = tail_bound(tree, cutoffs, rho, decays, constant, costs)
    if refinement is not None:
        inside, outside, outer_cutoffs = refinement
        envelope = length_reward(outside, constant, costs) - length_reward(inside, constant, costs)
        envelope += tail_bound(tree, outer_cutoffs, rho, decays, constant, costs)
        omitted = min(omitted, envelope)
    return value, omitted
