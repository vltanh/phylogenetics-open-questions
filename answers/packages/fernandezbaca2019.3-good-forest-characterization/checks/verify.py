#!/usr/bin/env python3
"""Independent enumeration against all actual spanning trees for small graphs."""
from itertools import combinations
from fractions import Fraction
from pathlib import Path
import json
from solver import solve, connected


def powerset(xs):
    for k in range(len(xs) + 1):
        yield from combinations(xs, k)


def tree_costs(n, edges, marked, weights):
    costs = []
    for tree in combinations(edges, n - 1):
        if not connected(set(range(n)), tree):
            continue
        deg = [0] * n
        for u, v in tree:
            deg[u] += 1
            deg[v] += 1
        costs.append(sum((weights[v] for v in marked if deg[v] != 1), Fraction()))
    return costs


counts = {"graph_marking_cases": 0, "weighted_cases": 0, "set_cover_cases": 0}
for n in range(2, 6):
    pairs = list(combinations(range(n), 2))
    for edges in powerset(pairs):
        if not connected(set(range(n)), edges):
            continue
        for marked in powerset(list(range(n))):
            S = set(marked)
            if len(S) == n or any(u in S and v in S for u, v in edges):
                continue
            costs = tree_costs(n, edges, marked, {v: Fraction(1) for v in S})
            answer = solve(n, edges, marked)
            assert int(answer["internal_cost"]) == min(costs)
            counts["graph_marking_cases"] += 1
            weight = {v: Fraction((3 * v + 1) % 7, 3) for v in S}
            wanswer = solve(n, edges, marked, weight)
            assert Fraction(wanswer["internal_cost"]) == min(tree_costs(n, edges, marked, weight))
            counts["weighted_cases"] += 1

# Independent exhaustive set-cover optimum versus actual spanning-tree optimum.
for n in range(1, 4):
    subsets = list(powerset(list(range(n))))[1:]
    for family in powerset(subsets):
        if not family or set().union(*map(set, family)) != set(range(n)):
            continue
        m = len(family)
        if m > 4:
            continue
        edges = [(0, n + 1 + i) for i in range(m)]
        edges += [(x + 1, n + 1 + i) for i, s in enumerate(family) for x in s]
        answer = solve(n + 1 + m, edges, range(n + 1, n + 1 + m))
        optimum = min(len(B) for B in powerset(list(range(m)))
                      if set().union(*(set(family[i]) for i in B)) == set(range(n)))
        assert int(answer["internal_cost"]) == optimum
        counts["set_cover_cases"] += 1

report = {"status": "passed", **counts, "check_scope": "independent finite graph checks"}
Path(__file__).with_name("verification.json").write_text(json.dumps(report, indent=2) + "\n")
print(json.dumps(report, indent=2))
