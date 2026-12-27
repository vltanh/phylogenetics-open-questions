#!/usr/bin/env python3
"""Compare the exact algorithms to exhaustive walks and rational inequalities."""
from fractions import Fraction as F
from itertools import combinations, pairwise
import json
from pathlib import Path
import random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
from budgeted_routes import RouteProblem, sweep


def all_walks(roads, source, target, budget):
    def recurse(current, quota):
        if current == target:
            yield (), 0, 0
            return
        for i, (tail, head, r, time, toll) in enumerate(roads):
            if current == tail and r <= quota:
                for suffix, a, b in recurse(head, quota - r):
                    yield (i,) + suffix, time + a, toll + b
    return {path: (a, b) for path, a, b in recurse(source, budget)}


def pairwise_intersections(lines, lo, hi):
    return sorted({(a - c) / F(d - b) for (a, b), (c, d) in combinations(set(lines), 2)
                   if b != d and lo < (a - c) / F(d - b) < hi})


def validity(line, lines, lo, hi, epsilon):
    a, b = line
    for c, d in lines:
        if b == d:
            if a - c > epsilon:
                return None
        elif b > d:
            hi = min(hi, F(epsilon - a + c) / (b - d))
        else:
            lo = max(lo, F(epsilon - a + c) / (b - d))
    return (lo, hi) if lo <= hi else None


def check_case(roads, start, end, budget, epsilon, interval):
    lo, hi = interval
    p = RouteProblem(roads, start, end, budget)
    listed = all_walks(roads, start, end, budget)
    true_lines = set(listed.values())
    expected = {}
    result = sweep(p, lo, hi, epsilon)
    if not listed:
        assert result == {"checkpoints": [], "open_cells": [], "routes": []}
    else:
        for path, line in listed.items():
            r = validity(line, true_lines, lo, hi, epsilon)
            if r is not None:
                expected[path] = (line, r)
        observed = {r["road_indices"]: (r["line"], r["tariff_interval"]) for r in result["routes"]}
        assert len(observed) == len(result["routes"])
        assert observed == expected
    fixed = 0
    probes = {lo, hi, (lo + hi) / 2}
    crossings = [lo, *pairwise_intersections(true_lines, lo, hi), hi]
    probes.update(crossings)
    probes.update((a + b) / 2 for a, b in pairwise(crossings))
    target_points = {lo, hi} if listed else set()
    for t in sorted(probes):
        work = p.solve(t, epsilon)
        costs = {r: a + b * t for r, (a, b) in listed.items()}
        best = min(costs.values(), default=None)
        assert best == work.optimum
        ranked = list(work.routes())
        assert ranked == sorted(ranked, key=lambda item: item[0])
        assert len(ranked) == len({r for _, r in ranked})
        if best is None:
            assert not ranked
        else:
            assert {r: c for c, r in ranked} == {r: c for r, c in costs.items() if c <= best + epsilon}
            optimal = {listed[r] for r, c in costs.items() if c == best}
            assert work.support() == (min(optimal, key=lambda t: t[1]),
                                      max(optimal, key=lambda t: t[1]))
            if len(optimal) > 1:
                target_points.add(t)
        fixed += 1
    assert {r["tariff"] for r in result["checkpoints"]} == target_points
    return result, fixed, len(listed)


def main():
    roads = [
        ("S", "T", 4, 2, 4),
        ("S", "A", 1, 5, 0),
        ("A", "T", 2, 5, 0),
        ("S", "T", 3, 6, 2),
        ("S", "T", 3, 7, 2),
        ("S", "T", 5, 0, 0),
        ("A", "A", 1, 0, 0),
    ]
    fixture, fixed, walks = check_case(roads, "S", "T", 4, F(2), (F(0), F(4)))
    assert [p["tariff"] for p in fixture["checkpoints"]] == [0, 2, 4]
    ranges = {r["road_indices"]: r["tariff_interval"] for r in fixture["routes"]}
    assert ranges[3,] == (F(1), F(3)) and ranges[4,] == (F(3, 2), F(5, 2))
    assert (1, 6, 2) in ranges and (5,) not in ranges
    _, a, b = check_case(roads, "S", "T", 4, F(0), (F(0), F(4)))
    fixed, walks = fixed + a, walks + b
    bound_roads = [
        ("S", "B", 2, 0, 0), ("B", "T", 2, 0, 0),
        ("B", "T", 1, 100, 0), ("S", "T", 3, 10, 0),
    ]
    basic = RouteProblem(bound_roads, "S", "T", 3, multipliers=(0,)).solve(0)
    relaxed = RouteProblem(bound_roads, "S", "T", 3, multipliers=(0, 100)).solve(0)
    assert list(basic.routes()) == list(relaxed.routes()) == [(10, (3,))]
    assert len(basic.visited) == 3 and len(relaxed.visited) == 2
    rng = random.Random(19974)
    count = 2
    for i in range(126):
        vertices = "STAB"
        graph = [(rng.choice(vertices), rng.choice(vertices), rng.randrange(1, 4),
                  F(rng.randrange(7), rng.randrange(1, 4)), rng.randrange(5))
                 for _ in range(rng.randrange(3, 12))]
        if i % 5:
            graph.extend((("S", "T", 1, rng.randrange(8), rng.randrange(8)),
                          ("S", "A", 1, rng.randrange(4), rng.randrange(3)),
                          ("A", "T", 1, rng.randrange(4), rng.randrange(3))))
        end = "T" if i % 17 else "S"
        lo = F(rng.randrange(4), 2)
        hi = lo if i % 13 == 0 else lo + F(7, 2)
        _, a, b = check_case(graph, "S", end, rng.randrange(3, 9), F(rng.randrange(6), 2), (lo, hi))
        fixed, walks = fixed + a, walks + b
        count += 1
    print(json.dumps({"network_instances": count, "fixed_probes": fixed,
                      "exhaustive_walks": walks, "fixture_checkpoints": [0, 2, 4],
                      "pruning_fixture_states": [3, 2],
                      "route_4_qualifying_tariff": ["3/2", "5/2"]}, indent=2))


if __name__ == "__main__":
    main()
