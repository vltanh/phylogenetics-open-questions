#!/usr/bin/env python3
"""Independent labelled coalescent oracle and exact inverse checks.

The oracle builds all eligible pairs of labelled ancestral blocks in each
population.  It does not use the manuscript's three-state formulas.
Transient probabilities are finite sums of exp(-rate*t); decreasing
lineage count makes the integral recursion exact over Fraction.
"""

from __future__ import annotations

from collections import defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, product
import json
from pathlib import Path

from infer import cubic, feasible, invert, law


def canon(blocks):
    return tuple(sorted(tuple(sorted(b)) for b in blocks))


def edges(state, colours, groups):
    if isinstance(state, str):
        return {}
    answer = defaultdict(int)
    for i, j in combinations(range(len(state)), 2):
        a, b = state[i], state[j]
        ca, cb = colours[a[0]], colours[b[0]]
        assert all(colours[t] == ca for t in a)
        assert all(colours[t] == cb for t in b)
        if groups[ca] != groups[cb]:
            continue
        if ca != cb:
            target = "".join(sorted((ca, cb)))
        else:
            target = canon([block for k, block in enumerate(state) if k not in (i, j)] + [a + b])
        answer[target] += 1
    return dict(answer)


def finite_phase(distribution, colours, groups, survival):
    graph = {}

    def visit(state):
        if state in graph:
            return
        graph[state] = edges(state, colours, groups)
        for nxt in graph[state]:
            visit(nxt)

    for state in distribution:
        visit(state)
    order = sorted(graph, key=lambda s: (-len(s), repr(s)) if not isinstance(s, str) else (1, s))
    rates = {s: sum(graph[s].values()) for s in graph}
    coefficients = {s: defaultdict(Q) for s in graph}
    for state, weight in distribution.items():
        coefficients[state][rates[state]] += weight
    for state in order:
        for target, multiplicity in graph[state].items():
            lam = rates[target]
            for rate, coefficient in list(coefficients[state].items()):
                if not coefficient:
                    continue
                assert rate != lam, "A resonance would require a polynomial-time term."
                coefficient *= Q(multiplicity, lam - rate)
                coefficients[target][rate] += coefficient
                coefficients[target][lam] -= coefficient
    result = {s: sum((c * survival**r for r, c in poly.items()), Q())
              for s, poly in coefficients.items()}
    assert sum(result.values()) == sum(distribution.values())
    assert all(weight >= 0 for weight in result.values())
    return {s: w for s, w in result.items() if w}


def root_law(state, colours):
    @lru_cache(None)
    def rec(st):
        if isinstance(st, str):
            return tuple(Q(int(st == outcome)) for outcome in ("AB", "AC", "BC"))
        nxt = edges(st, colours, {"A": 0, "B": 0, "C": 0})
        rate = sum(nxt.values())
        assert rate > 0
        return tuple(sum((Q(multiplicity, rate) * rec(target)[j]
                          for target, multiplicity in nxt.items()), Q()) for j in range(3))
    return rec(state)


def oracle(x, y, allocation):
    colours = tuple(c for c, n in zip("ABC", allocation) for _ in range(n))
    initial = canon([(i,) for i in range(len(colours))])
    dist = finite_phase({initial: Q(1)}, colours, {"A": 0, "B": 1, "C": 2}, x)
    dist = finite_phase(dist, colours, {"A": 0, "B": 0, "C": 1}, y)
    return tuple(sum((weight * root_law(state, colours)[j] for state, weight in dist.items()), Q())
                 for j in range(3))


def outgroup(x, y):
    return 1 - 2*y/3 - x*y*y/9, y/3 + x*y*y/18, y/3 + x*y*y/18


def main():
    grid = [Q(1, 5), Q(1, 3), Q(1, 2), Q(2, 3), Q(4, 5), Q(1)]
    oracle_checks = inverse_checks = residual_checks = 0
    for x, y in product(grid, repeat=2):
        for allocation in ((1, 1, 1), (2, 1, 1), (1, 2, 1), (1, 1, 2)):
            if allocation == (1, 1, 1):
                expected = (1 - 2*y/3, y/3, y/3)
            elif allocation == (2, 1, 1):
                expected = law(x, y)
            elif allocation == (1, 2, 1):
                ab, ac, bc = law(x, y)
                expected = ab, bc, ac
            else:
                expected = outgroup(x, y)
            actual = oracle(x, y, allocation)
            assert actual == expected, (allocation, x, y, actual, expected)
            assert sum(actual) == 1 and min(actual) > 0
            oracle_checks += 1
        ab, ac, bc = law(x, y)
        u, v = 8*bc - 2*ac, 6*(ac - bc)
        assert u == y*(2 - x) and v == x*y**3 and feasible(u, v)
        if x < 1 and y < 1:
            assert v < u**3 and u + v < 2 and ab > ac > bc
        fit = invert(ac, bc, bits=48)
        xl, xr = map(Q, fit["x_interval"])
        yl, yr = map(Q, fit["y_interval"])
        assert xl <= x <= xr and yl <= y <= yr
        assert yr - yl == (min(u, 1) - u/2) / 2**48
        assert cubic(u, v, yl) <= 0 <= cubic(u, v, yr)
        inverse_checks += 1
        for z in (u/2, (u/2 + min(u, 1))/2, min(u, 1)):
            assert abs(z-y)*u*u <= 2*abs(cubic(u, v, z))
            residual_checks += 1
    assert outgroup(Q(1, 2), Q(1, 2)) == outgroup(Q(1850, 2401), Q(49, 100))
    for x, y in product(grid[:-1], repeat=2):
        w = 6*y + x*y*y
        assert 0 < y < 1 and 6*y < w < 6*y + y*y
        assert (w - 6*y)/y**2 == x
    invalid = [(Q(1, 3), Q(1, 3)), (Q(1, 5), Q(3, 10)),
               (Q(2, 5), Q()), (Q(49, 100), Q(1, 100))]
    for ac, bc in invalid:
        assert invert(ac, bc)["status"] == "outside_model_image"
    results = {"labelled_CTMC_laws": oracle_checks, "certified_inversions": inverse_checks,
               "residual_certificates": residual_checks, "outgroup_fibre_points": 25,
               "infeasible_inputs_rejected": len(invalid), "exact_ambiguity_witnesses": 1,
               "arithmetic": "Python Fraction; no simulation or floating-point probability checks"}
    print(json.dumps(results, indent=2))
    (Path(__file__).parent / "results.json").write_text(json.dumps(results, indent=2) + "\n")


if __name__ == "__main__":
    main()
