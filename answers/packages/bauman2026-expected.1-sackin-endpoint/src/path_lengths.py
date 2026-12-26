"""Finite split-tree computations for discrete rational split laws."""
from collections import defaultdict
from fractions import Fraction
from math import comb, log1p, prod


def binomial_mixture(trials, law):
    """Return probabilities of the smaller subtree count from zero to trials."""
    return [
        sum(weight * comb(trials, k) * u ** k * (1 - u) ** (trials - k)
            for weight, u in law)
        for k in range(trials + 1)
    ]


def internal_path_distributions(size, law):
    """Exact probabilities for each possible occupied internal path length."""
    distributions = [{0: Fraction(1)}]
    for m in range(1, size + 1):
        values = defaultdict(Fraction)
        for small, probability in enumerate(binomial_mixture(m - 1, law)):
            if probability == 0:
                continue
            large = m - 1 - small
            for left, p_left in distributions[small].items():
                for right, p_right in distributions[large].items():
                    values[left + right + m - 1] += probability * p_left * p_right
        distributions.append(dict(values))
    return distributions


def path_and_offshoot_means(size, law):
    """Expected edge totals from the major path and its smaller daughter trees."""
    path = [Fraction(0)]
    offshoot = [Fraction(0)]
    for m in range(1, size + 1):
        along = Fraction(0)
        away = Fraction(0)
        for small, probability in enumerate(binomial_mixture(m - 1, law)):
            large = m - 1 - small
            along += probability * (large + path[large])
            away += probability * (small + path[small] + offshoot[small] + offshoot[large])
        path.append(along)
        offshoot.append(away)
    return path, offshoot


def original_sackin_formula(leaves, law):
    """Bauman and Rosenberg's Eq. (7) for a finite split law."""
    moments = {
        j: sum(weight * (u ** j + (1 - u) ** j) for weight, u in law) - 1
        for j in range(2, leaves - 1)
    }
    return ((leaves * leaves + leaves - 2) // 2
            + sum(comb(leaves - 1, k) * prod(moments[j] for j in range(2, k))
                  for k in range(3, leaves)))


def drift_area(size, mean_minor_fraction):
    """Sum of positive deterministic path counts, divided by size squared."""
    value = size
    total = 0
    for _ in range(size):
        value = (1 - mean_minor_fraction) * (value - 1)
        total += max(0, value)
    return total / (size * size)


def endpoint_coefficient(c):
    return .5 if c == 0 else (c - log1p(c)) / c ** 2
