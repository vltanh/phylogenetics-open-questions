#!/usr/bin/env python3
"""Check flanked bridge reversal and the finite joint likelihood by independent sums."""

from collections import defaultdict
from fractions import Fraction as Q
from itertools import product
from math import prod

from critical_fid import (
    DELETE,
    INSERT,
    MATCH,
    STEPS,
    forward,
    matching_law,
    matching_weight,
    normalizer,
    pruning_likelihood,
    transitions,
)
from verify import enumerated_paths


def flanked_weight(word, matrix):
    states = (MATCH, *word, MATCH)
    return prod(matrix[u][v] for u, v in zip(states, states[1:]))


def gap_series(matrix, through):
    """Extract coefficients using multiplication by the generating denominator."""
    r = matrix[DELETE][DELETE]
    u = matrix[DELETE][INSERT]
    v = matrix[INSERT][DELETE]
    a = matrix[MATCH][DELETE]
    b = matrix[MATCH][INSERT]
    c = matrix[DELETE][MATCH]
    d = matrix[INSERT][MATCH]
    mm = matrix[MATCH][MATCH]
    denominator = {(0, 0): Q(1), (1, 0): -r, (0, 1): -r, (1, 1): r * r - u * v}
    numerator = {
        (0, 0): mm,
        (1, 0): a * c - r * mm,
        (0, 1): b * d - r * mm,
        (1, 1): a * u * d + b * v * c - r * (a * c + b * d) + mm * (r * r - u * v),
    }
    coefficients = {}
    for i, j in product(range(through + 1), repeat=2):
        coefficients[i, j] = numerator.get((i, j), 0) - sum(
            value * coefficients.get((i - dx, j - dy), 0)
            for (dx, dy), value in denominator.items() if dx or dy
        )
    return coefficients


def verify_reverse_and_series():
    flip = (MATCH, INSERT, DELETE)
    for x, gamma, s in ((Q(1, 3), Q(1), Q(4, 5)), (Q(2), Q(17, 7), Q(1, 8))):
        matrix = transitions(x, gamma, s)
        for size in range(7):
            for word in product(range(3), repeat=size):
                swapped_reverse = tuple(flip[state] for state in reversed(word))
                assert flanked_weight(word, matrix) == flanked_weight(swapped_reverse, matrix)
        assert flanked_weight((DELETE, INSERT), matrix) != flanked_weight((INSERT, DELETE), matrix)
        for (i, j), coefficient in gap_series(matrix, 7).items():
            assert coefficient == matching_weight(i, j, (), matrix)


def backward_distribution(n, m, matrix):
    """Multiply the precise roulette probabilities along every backward trace."""
    table = forward(n, m, matrix)
    result = defaultdict(Q)

    def visit(i, j, following, weight, pairs):
        if i == j == 0:
            result[tuple(reversed(pairs))] += weight
            return
        choices = [table[i][j][s] * matrix[s][following] for s in range(3)]
        total = sum(choices)
        for state, mass in enumerate(choices):
            if mass:
                a, b = STEPS[state]
                updated = pairs + ((i - 1, j - 1),) if state == MATCH else pairs
                visit(i - a, j - b, state, weight * Q(mass, total), updated)

    visit(n, m, MATCH, Q(1), ())
    return result


def verify_traceback():
    matrix = transitions(Q(2, 3), Q(5, 2), Q(1, 3))
    for n, m in product(range(4), repeat=2):
        weights = enumerated_paths(n, m, matrix)
        z = normalizer(n, m, matrix)
        assert backward_distribution(n, m, matrix) == {match: weight / z for match, weight in weights.items()}


def via_stationary_factors(lengths, matches, pi, subst, letters):
    stationary = prod(pi[value] for row in letters.values() for value in row)
    return stationary * prod(
        subst[u, v][letters[u][i]][letters[v][j]] / pi[letters[v][j]]
        for (u, v), h in matches.items() for i, j in h
    )


def verify_joint_law():
    pi = (Q(2, 5), Q(3, 5))
    lengths = {0: 1, 1: 2, 2: 1}
    edges = ((0, 1), (1, 2))
    stay = (Q(1, 3), Q(4, 7))
    subst = {
        edge: tuple(tuple(rate * (a == b) + (1 - rate) * mu for b, mu in enumerate(pi))
                    for a in range(len(pi)))
        for edge, rate in zip(edges, stay, strict=True)
    }
    bridge = transitions(Q(3, 2), Q(3, 2), Q(1, 5))
    laws = [enumerated_paths(lengths[u], lengths[v], bridge) for u, v in edges]
    joint = Q(0)
    for h, k in product(*laws):
        matches = dict(zip(edges, (h, k), strict=True))
        edge_mass = prod(matching_law(lengths[u], lengths[v], matching, bridge)
                         for (u, v), matching in matches.items())
        for x, z in product(range(2), repeat=2):
            observed = {0: (x,), 2: (z,)}
            oracle = sum(via_stationary_factors(
                lengths, matches, pi, subst, observed | {1: hidden}
            ) for hidden in product(range(2), repeat=lengths[1]))
            assert pruning_likelihood(lengths, matches, pi, subst, observed) == oracle
            joint += edge_mass * oracle
    assert joint == 1


if __name__ == "__main__":
    verify_reverse_and_series()
    verify_traceback()
    verify_joint_law()
    print("Independent reversal, coefficient, traceback and joint normalization checks passed.")
