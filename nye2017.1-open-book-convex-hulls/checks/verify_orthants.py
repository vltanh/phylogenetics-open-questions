#!/usr/bin/env python3
"""Exact checks of finite stabilization, original-pair absorption, and witnesses."""
import copy
import json
import random
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path

from orthant_solver import OrthantSpace, hull, point, support, verify


def independent_outer_certificate(result):
    """A feasible reciprocal potential, with a reaching walk at every vertex.

    Seed and edge inequalities imply every feasible potential lies below
    every walk value. Witness equality therefore proves componentwise
    maximality without rerunning the relaxation solver.
    """
    outer, seeds, updates = result["outer"], result["seeds"], result["updates"]
    if set(result["traces"]) != set(outer) or any(r <= 0 for r in outer.values()):
        return False
    x = {v: 1 / r for v, r in outer.items()}
    for v, r, witness in seeds:
        if v not in x or x[v] > 1 / r:
            return False
    for e in updates:
        if e.source in x:
            if e.target not in x or x[e.target] > e.reciprocal(x[e.source]):
                return False
    for v, (seed_index, path) in result["traces"].items():
        if not 0 <= seed_index < len(seeds) or len(path) > result["rounds"]:
            return False
        ray, r, witness = seeds[seed_index]
        z = 1 / r
        for index in path:
            if not 0 <= index < len(updates):
                return False
            e = updates[index]
            if ray != e.source:
                return False
            ray, z = e.target, e.reciprocal(z)
        if ray != v or z != x[v]:
            return False
    return True


def local_seed_checks(result):
    seeds, edges = result["seeds"], result["updates"]
    checked = returns = 0
    for e in edges:
        for f in edges:
            if e.target != f.source:
                continue
            a = (e.c / e.d) * (f.c / f.d)
            b = (f.c / f.d) / e.d + 1 / f.d
            if a < 1:
                fixed = b / (1-a)
                assert any(v == f.target and 1/r <= fixed for v, r, witness in seeds)
                checked += 1
            if not result["origin"] and e.source in result["active"]:
                assert f.target == e.source and a < 1
                fixed = b / (1-a)
                assert any(v == f.target and 1/r == fixed for v, r, witness in seeds)
                returns += 1
    return checked, returns


def random_point(space, rng):
    p = [F(0)] * space.rays
    mode = rng.randrange(10)
    if mode == 0:
        return tuple(p)
    if mode < 3 or not space.edges:
        p[rng.randrange(space.rays)] = F(rng.randrange(1, 20), rng.randrange(1, 6))
    else:
        u, v = rng.choice(sorted(space.edges))
        p[u] = F(rng.randrange(1, 20), rng.randrange(1, 6))
        p[v] = F(rng.randrange(1, 20), rng.randrange(1, 6))
    return tuple(p)


def main():
    rng = random.Random(20172026)
    graphs = []
    for n in range(2, 11):
        graphs.append(OrthantSpace(n, [(i, i+1) for i in range(n-1)]))
        if n >= 4:
            graphs.append(OrthantSpace(n, [(i, (i+1) % n) for i in range(n)]))
        for _ in range(3):
            a = rng.randrange(1, n)
            graphs.append(OrthantSpace(n, [(i, j) for i in range(a) for j in range(a, n)
                                          if rng.randrange(3) != 0]))
    # Reduced unrooted five-leaf BHV has the Petersen compatibility link.
    splits = list(combinations(range(5), 2))
    graphs.append(OrthantSpace(10, [(i, j) for i, j in combinations(range(10), 2)
                                   if set(splits[i]).isdisjoint(splits[j])]))
    cases = absorbs = returns = origin_absent = rejects = 0
    longest_witness = 0
    for space in graphs:
        for trial in range(16):
            count = rng.randrange(0, 10)
            sample = [random_point(space, rng) for _ in range(count)]
            result = hull(space, sample)
            assert verify(space, result)
            assert independent_outer_certificate(result)
            a, b = local_seed_checks(result)
            absorbs += a
            returns += b
            cases += 1
            origin_absent += not result["origin"]
            for seed, path in result["traces"].values():
                longest_witness = max(longest_witness, len(path))
            if result["outer"]:
                corrupted = copy.deepcopy(result)
                v = min(corrupted["outer"])
                corrupted["outer"][v] += 1
                assert not independent_outer_certificate(corrupted)
                rejects += 1
    # The original-pair-only formula fails already in Spider_3 x Spider_3.
    product = OrthantSpace(6, [(i, j) for i in range(3) for j in range(3, 6)])
    sample = [point((1,0,0,1,0,0)), point((0,1,0,0,2,0)), point((0,0,2,0,0,1))]
    result = hull(product, sample)
    assert 5 not in {u for u, r, witness in result["seeds"]}
    crossing, cone = product.crossings(product.axis_point(0, F(1,3)), sample[2])
    assert not cone and crossing[5] == F(1,7)
    assert result["outer"][5] == F(1,5)
    # Explicit origin-absent return: its fixed points are original crossings.
    path = OrthantSpace(4, [(0,1),(1,2),(2,3)])
    result = hull(path, [point((1,2,0,0)), point((0,0,2,1))])
    assert not result["origin"] and result["outer"] == result["inner"] == {1:F(1),2:F(1)}
    a, b = local_seed_checks(result)
    absorbs += a
    returns += b
    # A genuinely iterative instance: the final X_1 radius needs four
    # successive updates after original-pair seeding.
    sample = []
    for r, t, i, j in [(18,17,0,1),(18,1,0,0),(7,16,1,2),(19,10,0,0),(15,3,2,0)]:
        p = [0]*6
        p[i], p[3+j] = r, t
        sample.append(p)
    iterative = hull(product, sample)
    assert independent_outer_certificate(iterative)
    assert iterative["outer"][1] == F(299285, 143739)
    assert len(iterative["traces"][1][1]) == 4
    assert iterative["history"][2][0] != iterative["history"][3][0]
    assert iterative["history"][3][0] == iterative["history"][4][0]
    longest_witness = max(longest_witness, 4)
    # Empty origin-only space and isolated rays exercise dimensional degeneracies.
    zero = OrthantSpace(0, [])
    assert hull(zero, [])['polygons'] == {}
    assert hull(zero, [()])['polygons'] == {(): [()]}
    ray = OrthantSpace(1, [])
    interval = hull(ray, [(2,), (5,)])
    assert not interval['origin'] and interval['polygons'] == {(0,): [(F(2),), (F(5),)]}
    output = {
        "status": "exact rational checks passed; Lean not executed",
        "triangle_free_links": len(graphs), "random_hull_cases": cases,
        "origin_absent_cases": origin_absent,
        "two_step_original_seed_absorptions": absorbs,
        "origin_absent_fixed_seed_returns": returns,
        "independent_outer_certificates": cases,
        "corrupted_outer_certificates_rejected": rejects,
        "longest_observed_update_witness": longest_witness,
        "one_pass_counterexample": {"new_ray_radius": "1/7", "final_radius": "1/5"},
        "origin_absent_return_example": "both boundary radii exactly 1",
        "four_update_example": "X_1 = 299285/143739",
        "degenerate_cases": "empty sample, origin-only space, isolated-ray interval",
    }
    destination = Path(__file__).with_name("ORTHANT_RESULTS.json")
    destination.write_text(json.dumps(output, indent=2) + "\n")
    print(json.dumps(output, indent=2))


if __name__ == "__main__":
    main()
