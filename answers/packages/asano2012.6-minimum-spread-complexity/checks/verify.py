#!/usr/bin/env python3
"""Independent finite checks; no Lean process is invoked."""
import itertools
import json
from pathlib import Path
import random
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
from minimum_spread import (descendants, milp_candidate, normalized, realization,
                           run_count, score, solve, threshold_order)


def literal_intervals(row, order):
    positions = [i for i, x in enumerate(order) if x in row]
    return sum(i == 0 or positions[i-1] + 1 != p for i, p in enumerate(positions))


def inspect_graph(graph, n):
    vertices = set(graph["vertices"])
    edges = graph["edges"]
    assert len(vertices) == len(graph["vertices"])
    assert len(set(edges)) == len(edges)
    pred = {v: set() for v in vertices}; succ = {v: set() for v in vertices}
    for u, v in edges:
        assert u in vertices and v in vertices and u != v
        pred[v].add(u); succ[u].add(v)
        if v.startswith("h:"):
            assert graph["times"][u] == graph["times"][v]
        else:
            assert graph["times"][u] < graph["times"][v]
        assert not (u.startswith("h:") and v.startswith("h:"))
    assert not pred["root"] and len(succ["root"]) >= 2
    for v in vertices - {"root"}:
        if v.startswith("r:"):
            assert len(pred[v]) == 1 and len(succ[v]) >= 2
        elif v.startswith("h:"):
            assert len(pred[v]) >= 2 and len(succ[v]) == 1
        else:
            assert len(pred[v]) == 1 and not succ[v]
    depth = {"root": 0}
    todo = ["root"]
    while todo:
        v = todo.pop()
        for w in succ[v]:
            if w not in depth:
                depth[w] = depth[v] + 1; todo.append(w)
            else:
                assert depth[w] == depth[v] + 1
    assert set(depth) == vertices and max(depth.values()) == 3
    clusters = descendants(graph)
    assert clusters["root"] == frozenset(range(n))
    return clusters


def main():
    instances = []
    for n in range(2, 5):
        subsets = [frozenset(x for x in range(n) if mask >> x & 1) for mask in range(1 << n)]
        for rows in itertools.product(subsets, repeat=2):
            instances.append((n, rows))
    rng = random.Random(730122)
    for n in (5, 6, 7):
        for _ in range(12):
            rows = tuple(frozenset(x for x in range(n) if rng.randrange(2)) for _ in range(5))
            instances.append((n, rows))
    counts = {"network_instances": 0, "literal_order_comparisons": 0,
              "run_adjacency_checks": 0, "exact_solver_comparisons": 0,
              "milp_candidates": 0}
    for n, rows in instances:
        graph = realization(n, rows)
        clusters = inspect_graph(graph, n)
        expected = set(normalized(n, rows)) | {frozenset(range(n))} | {frozenset([x]) for x in range(n)}
        assert set(clusters.values()) == expected
        optimum = n
        for order in itertools.permutations(range(n)):
            matrix = max([1] + [literal_intervals(row, order) for row in rows])
            network = max(literal_intervals(row, order) for row in clusters.values())
            assert matrix == network == score(rows, order)
            optimum = min(optimum, matrix)
            counts["literal_order_comparisons"] += 1
            for row in rows:
                adjacency = sum(a in row and b in row for a, b in zip(order, order[1:]))
                assert run_count(row, order) + adjacency == len(row)
                counts["run_adjacency_checks"] += 1
        result = solve(n, rows)
        assert result["spread"] == optimum == score(rows, result["order"])
        counts["network_instances"] += 1
        counts["exact_solver_comparisons"] += 1
    # Positive optimum two: all pairs of four taxa cannot all be adjacent.
    fixture = json.loads((ROOT / "examples/four_taxa.json").read_text())
    result = solve(fixture["n"], fixture["rows"])
    assert result["spread"] == 2
    assert threshold_order(4, fixture["rows"], 1)[0] is None
    for n, rows in instances[::31] + [(4, fixture["rows"])]:
        order, record = milp_candidate(n, rows)
        exact = solve(n, rows)
        assert sorted(order) == list(range(n))
        assert score(rows, order) == exact["spread"]
        counts["milp_candidates"] += 1
    print(json.dumps({"status": "passed", **counts}, indent=2))


if __name__ == "__main__":
    main()
