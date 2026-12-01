#!/usr/bin/env python3
"""Independent labelled coalescent oracle, adapted with credit from PR305.
Now fixes sample allocation (2,1,1) and varies the species-tree cherry.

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


def oracle(x, y, cherry):
    allocation = (2, 1, 1)
    colours = tuple(c for c, n in zip("ABC", allocation) for _ in range(n))
    initial = canon([(i,) for i in range(len(colours))])
    dist = finite_phase({initial: Q(1)}, colours, {"A": 0, "B": 1, "C": 2}, x)
    dist = finite_phase(dist, colours, {c: int(c not in cherry) for c in "ABC"}, y)
    return tuple(sum((weight * root_law(state, colours)[j] for state, weight in dist.items()), Q())
                 for j in range(3))
