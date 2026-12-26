"""Exact topology certificates in the explicit witness neighborhoods."""

from fractions import Fraction
from itertools import product


PERMUTATIONS = {
    ("12|34", "13|24"): (0, 1, 2, 3),
    ("12|34", "14|23"): (0, 1, 3, 2),
    ("13|24", "14|23"): (0, 3, 2, 1),
}


def witnesses(states):
    first, second = {}, {}
    for i, j in product(range(states), repeat=2):
        if i == j:
            first[(i, i, j, j)] = second[(i, j, i, j)] = 4 * states
        else:
            first[(i, i, j, j)] = 1 + ({i, j} == {0, 2})
            second[(i, j, i, j)] = 1 + ({i, j} == {0, 1})
    return first, second


def witness_center(states):
    if states < 3:
        raise ValueError("the separating witness requires at least three states")
    first, second = witnesses(states)
    normalizer = sum(first.values()) + sum(second.values())
    center = {
        pattern: Fraction(first.get(pattern, 0) + second.get(pattern, 0), normalizer)
        for pattern in first.keys() | second.keys()
    }
    return center, Fraction(1, 16 * states**2 * normalizer)


def certify(probabilities, states, error_bound=0):
    """Return the topology pair, or None if no neighborhood certifies it.

    If the supplied rational error bound holds, the pair is the only one
    compatible with two-component stochastic GM quartet data. Input
    probabilities can omit patterns of zero mass.
    """
    center, radius = witness_center(states)
    error = Fraction(error_bound)
    observed = {tuple(x): Fraction(p) for x, p in probabilities.items()}
    if error < 0 or any(
        p < 0 or len(x) != 4 or any(i not in range(states) for i in x)
        for x, p in observed.items()
    ) or sum(observed.values()) != 1:
        raise ValueError("expected a probability vector and a nonnegative error bound")
    for pair, perm in PERMUTATIONS.items():
        target = {tuple(x[i] for i in perm): p for x, p in center.items()}
        distance = max(abs(observed.get(x, 0) - target.get(x, 0))
                       for x in observed.keys() | target.keys())
        if distance + error <= radius:
            return pair
    return None
