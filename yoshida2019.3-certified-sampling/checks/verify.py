#!/usr/bin/env python3
"""Independent finite/rational checks; no Lean compilation is invoked."""
import itertools
import json
import random
from fractions import Fraction as Q
from pathlib import Path

from model import (curve, enclosing_triangle, expand_tree, interval_costs, projection,
                   residual, solve, to_json, tropical_distance, verify_certificate)


def ultrametric(v):
    edges = [(0, 1), (0, 2), (1, 2), (0, 3), (1, 3), (2, 3)]
    u = {frozenset(e): d for e, d in zip(edges, v)}
    for triple in itertools.combinations(range(4), 3):
        heights = sorted(u[frozenset(e)] for e in itertools.combinations(triple, 2))
        assert heights[-1] == heights[-2]


def run():
    rng = random.Random(201903)
    count = {"projection_formula": 0, "nearest_projection_witnesses": 0,
             "interval_recurrence": 0, "brute_force_dp_instances": 0,
             "brute_force_subsets": 0, "strict_topology_samples": 0,
             "certificate_tampering_rejected": 0}
    grid = [Q(i) for i in range(-5, 2)]
    for size in range(1, 6):
        for chosen in itertools.combinations(grid, size):
            verts = [curve(s) for s in chosen]
            for numerator in range(-13, 6):
                t = Q(numerator, 2)
                p = projection(curve(t), verts)
                actual = tropical_distance(curve(t), p)
                assert actual == residual(t, chosen)
                assert (actual == 0) == (t in chosen)
                ultrametric(expand_tree(curve(t-10)))
                count["projection_formula"] += 1
                for _ in range(2):
                    coefficients = [Q(rng.randrange(-10, 11), 3) for _ in chosen]
                    y = tuple(max(c+v[j] for c, v in zip(coefficients, verts)) for j in range(3))
                    assert actual <= tropical_distance(curve(t), y)
                    count["nearest_projection_witnesses"] += 1
                b = max(chosen)+Q(3, 2)
                before = actual-2*max(t-max(chosen), 0)
                after = residual(t, chosen+(b,))-2*max(t-b, 0)
                gap = max(0, min(t-max(chosen), b-t))
                assert after == before+gap
                count["interval_recurrence"] += 1
    for n in range(2, 10):
        for repetition in range(8):
            x = sorted(Q(t, 3) for t in rng.sample(range(-60, 0), n))
            weights = [Q(rng.randrange(1, 10), rng.randrange(1, 5)) for _ in x]
            for k in range(1, min(5, n)+1):
                cert = solve(x, k, weights)
                verify_certificate(cert)
                scores = []
                for selected in itertools.combinations(range(n), k):
                    vertices = [curve(x[i]) for i in selected]
                    value = sum(w*tropical_distance(curve(t), projection(curve(t), vertices))
                                for t, w in zip(x, weights))
                    scores.append(value)
                    count["brute_force_subsets"] += 1
                assert min(scores) == cert["optimum"]
                count["brute_force_dp_instances"] += 1
    for _ in range(300):
        points = []
        for _ in range(rng.randrange(1, 30)):
            a, b = sorted(rng.sample(range(-100, 0), 2))
            points.append((Q(a, 3), Q(b, 3), Q(0)))
        vertices, coefficients = enclosing_triangle(points)
        assert all(v[0] < v[1] < v[2] == 0 for v in vertices)
        for v in vertices:
            ultrametric(expand_tree(v))
        for point in points:
            assert tropical_distance(point, projection(point, vertices)) == 0
            ultrametric(expand_tree(point))
            count["strict_topology_samples"] += 1
    fixture = json.loads(Path(__file__).with_name("fixture.json").read_text())
    cert = solve(fixture["parameters"], fixture["k"])
    verify_certificate(cert)
    for alteration in ("optimum", "entry", "predecessor", "selected"):
        bad = solve(fixture["parameters"], fixture["k"])
        if alteration == "optimum":
            bad["optimum"] += 1
        elif alteration == "entry":
            bad["table"][2][5] += 1
        elif alteration == "predecessor":
            bad["predecessor"][2][5] = 5
        else:
            bad["selected_indices"][1] = bad["selected_indices"][0]
        try:
            verify_certificate(bad)
        except AssertionError:
            count["certificate_tampering_rejected"] += 1
        else:
            raise AssertionError("Corrupt certificate accepted: "+alteration)
    n, k = len(fixture["parameters"]), fixture["k"]
    histogram = {}
    for selected in itertools.combinations(fixture["parameters"], k):
        value = sum(residual(Q(t), tuple(map(Q, selected))) for t in fixture["parameters"])
        histogram[str(value)] = histogram.get(str(value), 0)+1
    result = {"checks": count, "fixture": {
        "n": n, "k": k, "restricted_optimum": cert["optimum"],
        "selected_parameters": [cert["parameters"][i] for i in cert["selected_indices"]],
        "unrestricted_optimum": 0, "uniform_triple_loss_histogram": histogram,
        "uniform_triple_optimal_probability": Q(histogram[str(cert["optimum"])], sum(histogram.values())),
        "bellman_relaxations": cert["relaxations"],
    }, "lean_compilation": "NOT RUN; source review only"}
    Path(__file__).with_name("fixture-certificate.json").write_text(json.dumps(to_json(cert), indent=2)+"\n")
    Path(__file__).with_name("results.json").write_text(json.dumps(to_json(result), indent=2)+"\n")
    print(json.dumps(to_json(result), indent=2))


if __name__ == "__main__":
    run()
