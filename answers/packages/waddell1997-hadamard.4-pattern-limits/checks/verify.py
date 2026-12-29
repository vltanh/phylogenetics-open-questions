#!/usr/bin/env python3
"""Check the class laws, refresh moments, and explicit CFN example."""

from fractions import Fraction as F
from itertools import product
from math import log

from class_patterns import class_patterns


def check_periodic_and_transient():
    transition = [
        [0, F(1, 3), 0, F(2, 3), 0],
        [0, 0, 1, 0, 0],
        [0, 1, 0, 0, 0],
        [0, 0, 0, 1, 0],
        [0, 0, 0, 0, 1],
    ]
    emissions = [[1, 0], [1, 0], [0, 1], [F(1, 2), F(1, 2)], [0, 1]]
    expected = {(1, 2): (F(1, 2), F(1, 2)), (3,): (F(1, 2), F(1, 2))}
    assert class_patterns(transition, [1, 0, 0, 0, 0], emissions) == expected
    assert class_patterns(transition, [0, 0, 0, 0, 1], emissions) == {(4,): (0, 1)}


def check_two_state_models():
    comparisons = 0
    grid = [F(i, 4) for i in range(5)]
    for up, down, alpha, first, second in product(grid, repeat=5):
        kernel = [[1 - up, up], [down, 1 - down]]
        emissions = [[1 - first, first], [1 - second, second]]
        laws = class_patterns(kernel, [alpha, 1 - alpha], emissions)
        if up and down:
            expected = {(0, 1): ((down * (1 - first) + up * (1 - second)) / (up + down),
                                  (down * first + up * second) / (up + down))}
        elif up:
            expected = {(1,): (1 - second, second)}
        elif down:
            expected = {(0,): (1 - first, first)}
        else:
            expected = {}
            if alpha:
                expected[(0,)] = (1 - first, first)
            if alpha < 1:
                expected[(1,)] = (1 - second, second)
        assert laws == expected
        comparisons += 1
    return comparisons


def check_refresh_moments():
    comparisons = 0
    grid = [F(i, 4) for i in range(5)]
    for mix, first, second, refresh in product(grid, repeat=4):
        weights = [mix, 1 - mix]
        rates = [first, second]
        kernel = [
            [(1 - refresh) * (i == j) + refresh * weights[j] for j in range(2)]
            for i in range(2)
        ]
        mean = sum(weight * rate for weight, rate in zip(weights, rates))
        variance = sum(weight * (rate - mean) ** 2 for weight, rate in zip(weights, rates))
        moment = list(rates)
        for lag in range(1, 7):
            moment = [sum(entry * value for entry, value in zip(row, moment)) for row in kernel]
            cross = sum(
                weight * rate * value for weight, rate, value in zip(weights, rates, moment)
            )
            assert cross - mean**2 == (1 - refresh) ** lag * variance
            comparisons += 1
    return comparisons


def check_cfn():
    def mismatch(fidelity, exponent):
        return (1 - fidelity**exponent) / 2

    first, second = (mismatch(F(1, 2), exponent) for exponent in (1, 3))
    target = (first + second) / 2
    assert (first, second, target) == (F(1, 4), F(7, 16), F(11, 32))
    assert (first - target) ** 2 == F(9, 1024)
    for rate, expected in zip((F(0), F(1, 2), F(1)), (2, 1, 1)):
        kernel = [[1 - rate / 2, rate / 2], [rate / 2, 1 - rate / 2]]
        laws = class_patterns(kernel, [F(1, 2), F(1, 2)], [[1 - first, first], [1 - second, second]])
        assert len(laws) == expected
        assert {law[1] for law in laws.values()} == ({first, second} if rate == 0 else {target})

    def inverse(probability):
        lo, hi = 0.0, 1.0
        for _ in range(64):
            x = (lo + hi) / 2
            if (2 - x - x**3) / 4 < probability:
                hi = x
            else:
                lo = x
        return -log((lo + hi) / 2)

    assert inverse(first) < log(2) < inverse(second)
    assert abs(inverse(target) - log(2)) < 1e-12


if __name__ == "__main__":
    check_periodic_and_transient()
    model_count = check_two_state_models()
    moment_count = check_refresh_moments()
    check_cfn()
    print(f"Passed {model_count} exact two-state class checks, {moment_count} exact lag moments,")
    print("a periodic/transient check, and the binary distance example.")
