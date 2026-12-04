"""Finite-pattern likelihoods and paired predictive scores for synthetic trees."""

from fractions import Fraction
from itertools import product
from math import comb, log, prod


def transition(fidelity, parent, child, states):
    return (1 - fidelity) * Fraction(1, states) + fidelity * (parent == child)


def tree_law(states, parents, leaves, fidelities):
    """The root is vertex zero; parents and edge fidelities index vertices 1 onward."""
    law = dict.fromkeys(product(range(states), repeat=len(leaves)), Fraction(0))
    for labeling in product(range(states), repeat=len(parents) + 1):
        pattern = tuple(labeling[i] for i in leaves)
        probability = Fraction(1, states) * prod(
            transition(fidelity, labeling[parent], labeling[child], states)
            for child, (parent, fidelity) in enumerate(zip(parents, fidelities), 1)
        )
        law[pattern] += probability
    return law


def sitewise_ml(laws, observed):
    """Candidate laws can be all vertices of a compact fidelity box."""
    return max(laws, key=lambda law: law[observed])


def negative_log(probability):
    return -log(probability) if probability else float("inf")


def predictive_risk(truth, fit):
    return sum(
        float(px * py) * negative_log(fit[x][y])
        for x, px in truth.items()
        for y, py in truth.items()
        if px and py
    )


def paired_score(fit, x, y):
    """Use two independent patterns from the same site mechanism."""
    train = (negative_log(fit[x][x]) + negative_log(fit[y][y])) / 2
    cross = (negative_log(fit[x][y]) + negative_log(fit[y][x])) / 2
    return train, cross - train


def affine_law(base, slope, theta):
    return {x: a + theta * slope[x] for x, a in base.items()}


def affine_optimism(truth, lo, hi, slope):
    difference = {x: log(hi[x]) - log(lo[x]) for x in truth}
    probability_plus = sum(p for x, p in truth.items() if slope[x] > 0)
    average = sum(float(p) * difference[x] for x, p in truth.items())
    positive_average = sum(float(p) * difference[x] for x, p in truth.items() if slope[x] > 0)
    return positive_average - float(probability_plus) * average


def bernoulli_optimism(truth, lo, hi, repeats):
    """Expected optimism for clipped ML fit and test on equally many replicates."""
    terms = []
    for count in range(repeats + 1):
        fitted = min(hi, max(lo, count / repeats))
        terms.append(log(fitted / (1 - fitted)))
    return repeats * truth * (1 - truth) * sum(
        comb(repeats - 1, count) * truth**count * (1 - truth)**(repeats - 1 - count)
        * (terms[count + 1] - terms[count])
        for count in range(repeats)
    )
