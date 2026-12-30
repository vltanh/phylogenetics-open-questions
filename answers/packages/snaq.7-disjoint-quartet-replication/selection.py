"""Exact predictive comparison of networks from quartet concordance factors."""

from fractions import Fraction
from math import factorial, prod


def _counts(rows):
    if not rows or any(len(c) != 3 or any(type(x) is not int or x < 0 for x in c)
                       for c in rows):
        raise ValueError("Each quartet needs nonnegative integer counts for its topologies")
    if len({sum(c) for c in rows}) != 1:
        raise ValueError("The quartets must use the same loci")


def _weights(rows, weights):
    w = (1,) * len(rows) if weights is None else tuple(weights)
    if len(w) != len(rows) or any(type(x) is not int or x < 0 for x in w) or sum(w) == 0:
        raise ValueError("Use nonnegative integer weights of positive total")
    return w


def _threshold(alpha, total):
    alpha = Fraction(alpha)
    if not 0 < alpha < 1:
        raise ValueError("Choose a significance level between zero and one")
    return alpha ** total


def predictive(c):
    """Probability of an ordered sequence under add-one prediction."""
    return Fraction(2 * prod(factorial(x) for x in c), factorial(sum(c) + 2))


def fitted(c, row):
    p = tuple(map(Fraction, row))
    if len(p) != 3 or any(x <= 0 for x in p) or sum(p) != 1:
        raise ValueError("A candidate must give positive probabilities summing to one")
    return prod(x**n for x, n in zip(p, c))


def tree_supremum(c):
    """Supremum over the resolved tree topologies, including length limits."""
    t = sum(c)
    if not t:
        return Fraction(1)
    best = max(c)
    return Fraction(best, t)**best * Fraction(t - best, 2*t)**(t - best)


def tree_test(rows, alpha=Fraction(1, 20), weights=None):
    """Reject every tree if the product of quartet suprema is small enough."""
    _counts(rows)
    w = _weights(rows, weights)
    upper = prod(tree_supremum(c)**v for c, v in zip(rows, w))
    pred = prod(predictive(c)**v for c, v in zip(rows, w))
    return upper <= _threshold(alpha, sum(w)) * pred


def select(rows, models, cap, alpha=Fraction(1, 20), weights=None):
    """Return the least passing rank in a finite model list, or cap + 1.

    Each model is a pair of its nonnegative rank and a list of quartet
    probability triples. Rank j includes every listed model of rank at most j.
    """
    _counts(rows)
    if type(cap) is not int or cap < 0:
        raise ValueError("The rank cap must be a nonnegative integer")
    w = _weights(rows, weights)
    cutoff = _threshold(alpha, sum(w)) * prod(predictive(c)**v for c, v in zip(rows, w))
    result = cap + 1
    for rank, table in models:
        if type(rank) is not int or rank < 0 or len(table) != len(rows):
            raise ValueError("Invalid model rank or number of quartets")
        score = prod(fitted(c, p)**v for c, p, v in zip(rows, table, w))
        if score > cutoff:
            result = min(rank, result)
    return result
