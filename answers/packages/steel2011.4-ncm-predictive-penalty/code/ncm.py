"""Finite-pattern likelihoods and paired predictive scores for synthetic trees."""

from fractions import Fraction
from itertools import product
from math import fsum, log, log1p, prod


def transition(fidelity, parent, child, states):
    return (1 - fidelity) * Fraction(1, states) + fidelity * (parent == child)


def tree_law(states, parents, leaves, fidelities):
    """The root is vertex zero; parents and edge fidelities index vertices 1 onward."""
    law = dict.fromkeys(product(range(states), repeat=len(leaves)), Fraction(0))
    for labeling in product(range(states), repeat=len(parents) + 1):
        pattern = tuple(labeling[i] for i in leaves)
        probability = Fraction(1, states) * prod(
            transition(fidelity, labeling[parent], labeling[child], states)
            for child, (parent, fidelity) in enumerate(zip(parents, fidelities, strict=True), 1)
        )
        law[pattern] += probability
    return law


def sitewise_ml(laws, observed):
    """Candidate laws can be all vertices of a compact fidelity box."""
    return max(laws, key=lambda law: law[observed])


def negative_log(probability):
    if probability == 0:
        return float("inf")
    if isinstance(probability, Fraction):
        if Fraction(1, 2) < probability <= 1:
            return -log1p(-float(1 - probability))
        return log(probability.denominator) - log(probability.numerator)
    return -log(probability)


def predictive_risk(truth, fit):
    risk = 0.0
    for x, px in truth.items():
        for y, py in truth.items():
            if not (px and py):
                continue
            probability = fit[x][y]
            if probability == 0:
                return float("inf")
            risk += float(px * py) * negative_log(probability)
    return risk


def paired_score(fit, x, y):
    """Use two independent patterns from the same site mechanism."""
    train = (negative_log(fit[x][x]) + negative_log(fit[y][y])) / 2
    cross = (negative_log(fit[x][y]) + negative_log(fit[y][x])) / 2
    return train, cross - train


def affine_law(base, slope, theta):
    return {x: a + theta * slope[x] for x, a in base.items()}


def affine_optimism(truth, lo, hi, slope):
    difference = {x: negative_log(lo[x]) - negative_log(hi[x]) for x in truth}
    probability_plus = sum(p for x, p in truth.items() if slope[x] > 0)
    average = sum(float(p) * difference[x] for x, p in truth.items())
    positive_average = sum(float(p) * difference[x] for x, p in truth.items() if slope[x] > 0)
    return positive_average - float(probability_plus) * average


def bernoulli_optimism(truth, lo, hi, repeats):
    """Expected optimism for clipped ML fit and test on equally many replicates."""
    if repeats < 1 or not 0 < lo < hi < 1 or not 0 <= truth <= 1:
        raise ValueError("expected a positive replicate count and probabilities in range")
    if truth in (0, 1):
        return 0.0
    terms = []
    for count in range(repeats + 1):
        fitted = min(hi, max(lo, count / repeats))
        terms.append(log(fitted / (1 - fitted)))

    # Scale the binomial weights by their mass at a mode to keep them bounded.
    size = repeats - 1
    mode = min(size, int(repeats * truth))
    weights = [0.0] * repeats
    weights[mode] = 1.0
    for k in range(mode, 0, -1):
        weights[k - 1] = weights[k] * (k / (size - k + 1)) * ((1 - truth) / truth)
    for k in range(mode, size):
        weights[k + 1] = weights[k] * ((size - k) / (k + 1)) * (truth / (1 - truth))
    difference = fsum(weight * (terms[k + 1] - terms[k]) for k, weight in enumerate(weights))
    return repeats * truth * (1 - truth) * difference / fsum(weights)
