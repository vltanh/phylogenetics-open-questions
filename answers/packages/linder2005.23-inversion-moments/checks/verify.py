#!/usr/bin/env python3
from itertools import product
from math import exp
from pathlib import Path
import random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from exposure import concordances, design, estimate, frequencies, invert, reverse_complement, solve


def expected_checks():
    initial = (3, -5, 6, -2, -1, 4)
    n = len(initial)
    rates = (1, 2, 4)
    ks = frequencies(n, len(rates))
    matrix = design(n, len(rates))
    events = [(start, length, rates[length - 1] / (n * sum(rates)))
              for start in range(n) for length in range(1, len(rates) + 1)]
    expected = [1 - sum(coef * rate for coef, rate in zip(row, rates)) / (n * sum(rates))
                for row in matrix]
    for updates in (1, 2):
        totals = [0j] * len(ks)
        for sequence in product(events, repeat=updates):
            word, prob = initial, 1
            for start, length, probability in sequence:
                word = invert(word, start, length)
                prob *= probability
            for i, value in enumerate(concordances(initial, word, ks, align=False)):
                totals[i] += prob * value
        assert all(abs(value - target ** updates) < 1e-12 for value, target in zip(totals, expected))
    for n in (8, 9, 40, 100):
        eta = (0.031, 0.018, 0.012, 0.007)
        matrix = design(n, len(eta))
        rhs = [sum(x * y for x, y in zip(row, eta)) for row in matrix]
        result = solve(matrix, rhs)
        assert max(abs(x - y) for x, y in zip(result, eta)) < 1e-12
    print("One- and two-event expectations and four frequency inversions passed")


def orientation_ties():
    left = tuple(range(1, 9))
    right = (1, -2, 3, -4, 5, -6, 7, -8)
    ks = frequencies(len(left), 3)
    assert concordances(left, right, ks)[0] == 0
    assert abs(concordances(left, reverse_complement(right), ks, align=False)[1]) > 0.99
    base = estimate(left, right, 3)
    def representations(word):
        for w in (word, reverse_complement(word)):
            for i in range(len(w)):
                yield w[i:] + w[:i]
    for a, b in product(representations(left), representations(right)):
        observed = estimate(a, b, 3)
        assert all(abs(x - y) < 1e-10 for x, y in zip(base, observed))


def evolve(word, exposures, rng):
    n = len(word)
    rate = n * sum(exposures)
    elapsed = rng.expovariate(rate)
    while elapsed < 1:
        length = rng.choices(range(1, len(exposures) + 1), weights=exposures)[0]
        word = invert(word, rng.randrange(n), length)
        elapsed += rng.expovariate(rate)
    return word


def simulated_quartet():
    n = 18000
    rng = random.Random(139)
    root = tuple(range(1, n + 1))
    internal = (0.038, 0.024, 0.011)
    left = root
    right = evolve(root, internal, rng)
    tips = [(0.008, 0.006, 0.004), (0.009, 0.005, 0.002),
            (0.005, 0.009, 0.002), (0.007, 0.004, 0.003)]
    leaves = [evolve(parent, eta, rng) for parent, eta in zip((left, left, right, right), tips)]
    observed = []
    for i, word in enumerate(leaves):
        shift = rng.randrange(n)
        changed = word[shift:] + word[:shift]
        observed.append(reverse_complement(changed) if i % 2 else changed)
    matrix = {}
    largest_error = 0
    for i in range(4):
        for j in range(i + 1, 4):
            actual = tuple(tips[i][l] + tips[j][l] + (internal[l] if i < 2 <= j else 0)
                           for l in range(3))
            fit = estimate(observed[i], observed[j], 3)
            baseline = estimate(leaves[i], leaves[j], 3)
            assert all(abs(x - y) < 1e-10 for x, y in zip(fit, baseline))
            error = max(abs(x - y) for x, y in zip(fit, actual))
            largest_error = max(largest_error, error)
            assert error < 0.022
            matrix[i, j] = sum(fit)
    assert matrix[0, 1] + matrix[2, 3] < min(matrix[0, 2] + matrix[1, 3],
                                            matrix[0, 3] + matrix[1, 2])
    print(f"Gauge-invariant synthetic quartet passed; largest exposure error {largest_error:.6f}")


def boundary_design():
    """Test discrete frequencies at the shortest permitted circumference."""
    for length in range(1, 11):
        for n in (2 * length, 2 * length + 1):
            ks = frequencies(n, length)
            assert ks == sorted(set(ks)) and ks[0] == 0 and ks[-1] <= n // 2
            matrix = design(n, length)
            for col in range(length):
                fit = solve(matrix, [row[col] for row in matrix])
                assert max(abs(value - (i == col)) for i, value in enumerate(fit)) < 1e-10


if __name__ == "__main__":
    boundary_design()
    expected_checks()
    orientation_ties()
    simulated_quartet()
