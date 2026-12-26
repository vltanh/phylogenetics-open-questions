#!/usr/bin/env python3
"""Independent exact arithmetic checks; no Lean compilation is invoked."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations, product
import json
from math import comb, prod
from pathlib import Path

from mismatch_survival import (brute_pair, count_pair, population_curve,
                              rational_prony, survival_probability, transform)


def strings(maximum):
    return ["".join(s) for n in range(maximum + 1) for s in product("01", repeat=n)]


def finite_pair_outcomes(tables):
    alphabet = range(len(tables[0]))
    states = list(product(alphabet, repeat=2))
    for pairs in product(states, repeat=len(tables)):
        mass = prod((table[x][y] for table, (x, y) in zip(tables, pairs)), start=Q(1))
        if mass:
            yield tuple(p[0] for p in pairs), tuple(p[1] for p in pairs), mass


def symmetric_table(p):
    return [[p / 2, (1 - p) / 2], [(1 - p) / 2, p / 2]]


def check_counter():
    number = 0
    for left in strings(4):
        for right in strings(4):
            for maximum in range(1, min(len(left), len(right)) + 1):
                for budget in range(min(maximum, 2) + 1):
                    assert count_pair(left, right, maximum, budget) == brute_pair(left, right, maximum, budget)
                    number += 1
    assert count_pair("", "A", 2, 0) == [0, 0, 0]
    return number


def check_overlapping_laws():
    number = outcomes = 0
    tablesets = [[symmetric_table(Q(2, 3)), symmetric_table(Q(3, 4)),
                  symmetric_table(Q(4, 5)), symmetric_table(Q(1, 2))],
                 [[[Q(2, 15), Q(1, 5), Q(0)], [Q(1, 5), Q(2, 15), Q(0)],
                   [Q(0), Q(0), Q(1, 3)]]] * 3]
    for tables in tablesets:
        a, length = len(tables[0]), len(tables)
        for table in tables:
            assert all(sum(row) == Q(1, a) for row in table)
            assert all(sum(table[i][j] for i in range(a)) == Q(1, a) for j in range(a))
        distributions = {(i, j, k): defaultdict(Q)
                         for i in range(length) for j in range(length)
                         for k in range(1, min(length - i, length - j) + 1)}
        total_mass = Q(0)
        for left, right, mass in finite_pair_outcomes(tables):
            outcomes += 1
            total_mass += mass
            for (i, j, k), distribution in distributions.items():
                pattern = tuple(left[i + t] == right[j + t] for t in range(k))
                distribution[pattern] += mass
        assert total_mass == 1
        for (i, j, k), distribution in distributions.items():
            for pattern in product((False, True), repeat=k):
                if i == j:
                    ps = [sum(tables[i + t][x][x] for x in range(a)) for t in range(k)]
                    expected = prod((p if b else 1 - p for p, b in zip(ps, pattern)), start=Q(1))
                else:
                    expected = Q(1, a) ** sum(pattern) * Q(a - 1, a) ** (k - sum(pattern))
                assert distribution[pattern] == expected
                number += 1
    return number, outcomes


def check_actual_expectations():
    # Independent all-assignment sum for overlapping, full-start-universe counts.
    number = 0
    p, q, length, maximum = Q(3, 4), Q(1, 2), 5, 3
    counts = [[Q(0)] * (maximum + 1) for _ in range(3)]
    for left, right, mass in finite_pair_outcomes([symmetric_table(p)] * length):
        left, right = "".join(map(str, left)), "".join(map(str, right))
        for budget in range(3):
            actual = brute_pair(left, right, maximum, budget)
            counts[budget] = [x + mass * y for x, y in zip(counts[budget], actual)]
    homologous = length - maximum + 1
    background = homologous ** 2 - homologous
    for budget in range(3):
        expected = population_curve(maximum, budget, q, Q(background), [(p, Q(homologous))])
        assert counts[budget] == expected
        number += len(expected)
    return number


def check_population_algebra():
    number = prony = 0
    nodes = [Q(1, 3), Q(1, 2), Q(2, 3), Q(3, 4), Q(4, 5)]
    q = Q(1, 4)
    for s in range(1, 5):
        for chosen in combinations(nodes, s):
            components = [(p, Q(j + 2)) for j, p in enumerate(chosen)]
            for budget in range(4):
                for background in (Q(0), Q(7), Q(100)):
                    perfect = Q(3)
                    curve = population_curve(budget + 2 * s + 2, budget, q, background,
                                             components, perfect)
                    raw, moments = transform(curve, budget, q)
                    weights = [(p, h * (1 - p) ** (budget + 1) * (p - q)) for p, h in components]
                    assert moments == [sum((c * p ** n for p, c in weights), Q(0))
                                       for n in range(len(moments))]
                    recovered_background = (raw[0] - sum((h * (1 - p) ** (budget + 1)
                                                         for p, h in components), Q(0))) / (1 - q) ** (budget + 1)
                    assert recovered_background == background
                    assert curve[budget] - background - sum(h for _, h in components) == perfect
                    determinant = moments[0] * moments[2] - moments[1] ** 2
                    energy = sum((ci * cj * (pi - pj) ** 2 for pi, ci in weights
                                  for pj, cj in weights), Q(0))
                    assert 2 * determinant == energy
                    assert (determinant == 0) == (s == 1)
                    for n in range(len(moments) - 2):
                        assert moments[n + 1] ** 2 <= moments[n] * moments[n + 2]
                    if s == 1:
                        p, h = components[0]
                        assert moments[1] / moments[0] == p
                        assert moments[0] / ((1 - p) ** (budget + 1) * (p - q)) == h
                    if budget == 1 and background == 7:
                        assert rational_prony(moments, s) == weights
                        prony += 1
                    number += 1
    return number, prony


def check_prefix_events():
    number = 0
    for p in [Q(0), Q(1, 4), Q(1, 2), Q(3, 4), Q(1)]:
        for r in range(5):
            for n in range(8):
                k = n + r
                explicit = sum((p ** (k - len(A)) * (1 - p) ** (len(A) + 1)
                                for A in combinations(range(k), r)), Q(0))
                formula = comb(k, r) * (1 - p) ** (r + 1) * p ** n
                assert explicit == formula
                assert survival_probability(k, r, p) - survival_probability(k + 1, r, p) == formula
                number += 1
    return number


def check_error_bound():
    number = 0
    for p, v0, e0, e1 in product([Q(1, 4), Q(1, 2), Q(3, 4)],
                                [Q(1), Q(3)], [Q(0), Q(1, 4)], [Q(0), Q(1, 5)]):
        for a, b in product([Q(-1), Q(0), Q(1)], repeat=2):
            u0, u1 = v0 + a * e0, p * v0 + b * e1
            assert abs(u1 / u0 - p) <= (e1 + p * e0) / (v0 - e0)
            number += 1
    return number


def main():
    patterns, assignments = check_overlapping_laws()
    populations, recoveries = check_population_algebra()
    result = {
        "counter_comparisons": check_counter(),
        "full_sequence_assignments_for_overlap_law": assignments,
        "exact_pattern_probabilities": patterns,
        "actual_survival_expectation_bins": check_actual_expectations(),
        "terminating_prefix_checks": check_prefix_events(),
        "finite_mixture_population_cases": populations,
        "rational_prony_recoveries": recoveries,
        "deterministic_error_bound_cases": check_error_bound(),
        "arithmetic": "exact Fraction and SymPy Rational",
        "lean_compilation": "not run",
        "result": "PASS"
    }
    path = Path(__file__).with_name("verification.json")
    path.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
