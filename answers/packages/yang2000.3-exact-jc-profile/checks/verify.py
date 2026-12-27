"""Validate probabilities, boundary cases, lifting and exact-grid inequalities."""
from fractions import Fraction
from itertools import combinations_with_replacement, product
from json import dumps
from math import prod

import sympy as sp
from z3.z3num import Numeral

from classify import (
    X, Y, classify, coordinate_interval, critical_slices, maxima, pattern_weights,
    resolved_edges, split_interior, star_points,
)


def transition(x, u, v):
    return (1 + (3 if u == v else -1) * x) / 4


def hidden_probability(x, y, a, b, c):
    return sum(transition(x, state, a) * transition(x, state, b) *
               transition(y, state, c) / 4 for state in range(4))


def exact_value(counts, x, y):
    return prod(weight**n for weight, n in zip(pattern_weights(x, y), counts) if n)


def clock_grid(steps):
    return [(Fraction(x, steps), Fraction(y, steps))
            for x in range(steps + 1) for y in range(x + 1)]


def profiles_through(limit):
    for n in range(1, limit + 1):
        for items in combinations_with_replacement(range(5), n):
            yield tuple(items.count(k) for k in range(5))


def main():
    patterns = 0
    for x, y in clock_grid(6):
        weights = pattern_weights(x, y)
        assert weights[0] + 3 * weights[1] + 6 * weights[2] + 6 * weights[3] == 16
        for a, b, c in product(range(4), repeat=3):
            if a == b == c:
                kind = 0
            elif a == b:
                kind = 1
            elif a == c or b == c:
                kind = 2
            else:
                kind = 3
            assert weights[kind] == 64 * hidden_probability(x, y, a, b, c)
            patterns += 1

    grid = clock_grid(9)
    grid_comparisons = 0
    all_profiles = list(profiles_through(5))
    for row in all_profiles:
        n0, a, b, c, n4 = row
        top = max(a, b, c)
        fit = classify(row)
        counts = (n0, top, a + b + c - top, n4)
        stars = maxima(star_points(counts), counts)
        assert fit["finite_star_attains_its_own_supremum"] == any(y > 0 for _, y in stars)
        if fit["star_is_optimal"]:
            for x, y in grid:
                target = exact_value(counts, Numeral(str(x)), Numeral(str(y)))
                assert target <= exact_value(counts, *stars[0])
                grid_comparisons += 1

    expected = {
        (1, 0, 0, 0, 0): (True, True, [], []),
        (0, 0, 0, 0, 1): (True, False, [], []),
        (0, 1, 0, 0, 0): (False, False, ["12"], []),
        (9, 1, 0, 0, 0): (False, False, ["12"], ["12"]),
        (0, 1, 1, 0, 0): (False, False, ["12", "23"], []),
        (0, 1, 1, 1, 0): (True, True, [], []),
        (10, 2, 1, 1, 40): (True, False, [], []),
        (48, 1, 0, 0, 151): (False, False, ["12"], ["12"]),
        (424, 147, 26, 29, 15): (False, False, ["12"], ["12"]),
    }
    for row, answer in expected.items():
        fit = classify(row)
        assert (fit["star_is_optimal"], fit["finite_star_is_optimal"],
                fit["resolved_optimal_cherries"], fit["finite_resolved_optimal_cherries"]) == answer
    # A rational star witness establishes interior star maxima despite weak pair agreement.
    assert Fraction(48 + 1, 200) < Fraction(1, 4)
    assert exact_value((48, 1, 0, 151), Fraction(1, 10), Fraction(1, 10)) > 1

    chs = (424, 147, 55, 15)
    x, y = maxima([*star_points(chs), *resolved_edges(chs), *split_interior(chs)], chs)[0]
    xl, xh = coordinate_interval(x, 8)
    yl, yh = coordinate_interval(y, 8)
    assert Fraction(924, 1000) < xl < xh < Fraction(925, 1000)
    assert Fraction(654, 1000) < yl < yh < Fraction(655, 1000)

    # A smooth constant-score arc and a higher-degree exact lift, independent of the JC data.
    poly = lambda expression: sp.Poly(expression, X, Y, domain=sp.QQ)
    assert critical_slices(poly(2 * Y - X), poly(-2 * (2 * Y - X))) == [
        (Numeral("1/2"), Numeral("1/4"))
    ]
    (u, v), = critical_slices(poly(2 * X**2 - 1), poly(X - Y - Y**2))
    assert 0 < v < u < 1 and 2 * u**2 == 1 and u == v + v**2

    print(dumps({
        "exhaustive_profiles_with_at_most_five_sites": len(all_profiles),
        "full_hidden_state_probability_comparisons": patterns,
        "exact_grid_inequalities_on_star_profiles": grid_comparisons,
        "targeted_boundary_or_source_examples": len(expected),
        "synthetic_critical_systems": 2,
        "published_641_site_example_attenuation_intervals": [
            [str(xl), str(xh)], [str(yl), str(yh)],
        ],
    }, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
