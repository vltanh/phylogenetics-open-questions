"""Exact checks for adaptive surveys and the binary Monge implementation."""

from fractions import Fraction as F
from itertools import combinations

from adaptive import adaptive_survey, best_survey, binary_knots, global_grid_gap, potts_update


def chord_gap(law, knots, objective):
    total = F(0)
    for x, weight in law.items():
        for a, b in zip(knots, knots[1:]):
            if a <= x <= b:
                linear = ((b-x)*objective(a)+(x-a)*objective(b))/(b-a)
                total += weight*(linear-objective(x))
                break
    return total


def check_binary():
    law = {F(i, 12): F(i+1, 77) for i in range(1, 12)}
    coords = sorted(law)
    objectives = (lambda x: x*x, lambda x: x*x+abs(x-F(1, 3)))
    for objective in objectives:
        for i, j, k, l in combinations(range(len(coords)), 4):
            a, b, c, d = (coords[t] for t in (i, j, k, l))
            assert chord_gap(law, [a, c], objective) + chord_gap(law, [b, d], objective) <= (
                chord_gap(law, [a, d], objective) + chord_gap(law, [b, c], objective)
            )
        for budget in (2, 3, 4, 6):
            knots, slack = binary_knots(law, [], budget, objective)
            assert slack == chord_gap(law, knots, objective)
            assert slack == min(
                chord_gap(law, [coords[0], *inner, coords[-1]], objective)
                for inner in combinations(coords[1:-1], budget-2)
            )
    law = {x: F(1, 4) for x in (F(0), F(1, 4), F(3, 4), F(1))}
    objective = lambda x: abs(x-F(1, 2))
    _, atom_only = binary_knots(law, [], 3, objective)
    knots, slack = binary_knots(law, [F(1, 2)], 3, objective)
    assert atom_only > 0 and slack == 0 and F(1, 2) in knots


def check_concentration():
    epsilon = F(1, 120)
    center = F(1, 3)
    point = (center+epsilon, center-epsilon, center)
    law = {point[i:]+point[:i]: F(1, 3) for i in range(3)}
    atoms, slack = adaptive_survey(law, 3, 0)
    assert len(atoms) == 3 and slack == 4*epsilon**2
    assert global_grid_gap(law, 3) == 2*epsilon*(F(1, 3)-epsilon)
    assert global_grid_gap(law, 3) > 19*slack


def check_potts():
    init = {tuple(F(i == j) for j in range(3)): F(1, 3) for i in range(3)}
    exact = current = init
    for _ in range(3):
        exact = potts_update(exact, F(1, 3), 2)
        update = potts_update(current, F(1, 3), 2)
        current, gap, method = best_survey(update, 15, 8)
        true_second = sum(w*sum(x*x for x in p) for p, w in exact.items())
        survey_second = sum(w*sum(x*x for x in p) for p, w in current.items())
        assert true_second <= survey_second
        assert len(current) <= 15
    atoms, gap, method = best_survey(exact, 15, 8)
    assert len(exact) == 231 and len(atoms) == 15 and method == "span"
    assert gap < F(14, 1000) < F(35, 1000) < global_grid_gap(exact, 4)


if __name__ == "__main__":
    check_binary()
    check_concentration()
    check_potts()
    print("Checked binary Monge costs, brute-force knot optima, and the objective breakpoint example")
    print("Checked exact simplex surveys, the fixed-grid separation, and recursive Potts bounds")
