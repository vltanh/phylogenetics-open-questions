"""Exact checks of the obstruction, fitted radii and safe reductions."""

from fractions import Fraction as F
from itertools import combinations
from random import Random

from solve import (collapse, fit_upper, guarded_reduction, key, lower_bound, q_scores, run,
                   tree_distances)


def witness():
    a, b, i, j = "a", "b", "i", "j"
    rest = tuple(f"x{k}" for k in range(5))
    labels = (a, b, i, j, *rest)
    edges = [(a, "p", F(4)), (i, "p", F(4)), (b, "q", F(4)), (j, "q", F(4)),
             ("p", "v", F(3, 2)), ("q", "v", F(3, 2)), ("v", "w", F(17, 4))]
    edges += [("w", x, F(1, 100)) for x in rest]
    additive = tree_distances(edges, labels)
    D = additive.copy()
    for ab in (("a", "b"), ("a", "i"), ("b", "j")):
        D[ab] += 1
    for ab in (("a", "j"), ("b", "i"), ("i", "j")):
        D[ab] -= 1
    for x in rest:
        for v in ("a", "b"):
            D[v, x] -= 1
        for v in ("i", "j"):
            D[v, x] += 1
    return labels, D, additive


def fitted_reduction(labels, weight):
    """The exact upper-bound tree in the obstruction proof."""
    if weight > F(1, 2):
        fit = fitted_reduction(labels, 1 - weight)
        swap = {"a": "b", "b": "a"}
        return {key(swap.get(a, a), swap.get(b, b)): d for (a, b), d in fit.items()}
    t = 1 + weight / 4
    rest = tuple(v for v in labels if v not in ("a", "b", "i"))
    h = F(4) + F(3, 2) + F(17, 4) + F(1, 100)
    edges = [("b", "left", (11 + 2 * weight - 2 * t) / 2),
             ("i", "left", (7 + 2 * t) / 2),
             ("left", "right", (5 - weight - 2 * t) / 2),
             ("a", "right", 6 - t),
             ("right", "x-root", h - 7 + t - F(1, 100))]
    edges += [("x-root", x, F(1, 100)) for x in rest]
    return tree_distances(edges, labels)


def test_obstruction():
    leaves, D, fit = witness()
    for a, b, c in combinations(leaves, 3):
        distances = sorted((D[a, b], D[a, c], D[b, c]))
        assert distances[-1] <= sum(distances[:2])
    assert fit_upper(D, fit) == lower_bound(D, leaves, None) == 1
    Q = q_scores(D, leaves)
    assert Q["i", "j"] == -F(478, 5)
    assert all(d > Q["i", "j"] for p, d in Q.items() if p != ("i", "j"))
    reduced_leaves = tuple(v for v in leaves if v != "j")
    for k in range(101):
        weight = F(k, 100)
        expected = 1 + min(weight, 1-weight) / 4
        reduced = collapse(D, "i", "j", weight)
        assert lower_bound(reduced, reduced_leaves, None) == expected
        assert fit_upper(reduced, fitted_reduction(reduced_leaves, weight)) == expected
        for shift in (F(-5), F(3, 7), F(97)):
            shifted = collapse(D, "i", "j", weight, shift)
            assert lower_bound(shifted, reduced_leaves, None) == expected
    result = run(leaves, D, fit, budget=None)
    assert result["steps"][0]["weight"] == "1"
    assert result["steps"][0]["certifying_interval"] is None
    assert ("a", "b", "i", "j") in [tuple(s) for s in result["splits"]]
    assert run(leaves, D, budget=32)["steps"][0]["pair"] == ["i", "j"]
    return len(result["steps"])


def test_guard():
    leaves, D, fit = witness()
    chosen = guarded_reduction(D, fit, leaves, "a", "i", F(1, 2), None)
    reduced, reduced_fit, weight, bound, interval = chosen
    assert weight == F(1, 2) and interval == (F(0), F(1))
    assert fit_upper(reduced, reduced_fit) <= bound == 1
    rng = Random(140987)
    outcomes = {"interior": 0, "certified endpoint": 0, "fallback": 0}
    for _ in range(100):
        perturbed = {p: d + F(rng.randint(-5, 5), 1000) for p, d in fit.items()}
        data = run(leaves, perturbed, fit, target=F(rng.randint(1, 9), 10), budget=None)
        assert ("a", "b", "i", "j") in [tuple(s) for s in data["splits"]]
        for step in data["steps"]:
            if step["certifying_interval"] is None:
                assert F(step["weight"]) in (0, 1)
                outcomes["fallback"] += 1
            else:
                assert F(step["after_reference_upper"]) <= F(step["before_lower"])
                category = "interior" if 0 < F(step["weight"]) < 1 else "certified endpoint"
                outcomes[category] += 1
    assert all(outcomes.values())
    return outcomes


if __name__ == "__main__":
    print(f"Checked 101 weights with four shifts and {test_obstruction()} guarded steps.")
    print(f"Checked 100 perturbed inputs: {test_guard()}.")
