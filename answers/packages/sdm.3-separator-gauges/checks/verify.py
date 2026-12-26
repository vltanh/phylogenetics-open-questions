#!/usr/bin/env python3
"""Independent exact checks using graph paths and the original SDM objective.

These checks do not compile Lean. Graph distances are obtained by traversal,
not from the path-word/formula implementation in the Lean draft.
"""
from collections import defaultdict, deque
from fractions import Fraction as Q
from itertools import combinations, product
from pathlib import Path
import importlib.util
import json
import sys

import sympy as sp

ROOT = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location("calibration", ROOT / "src/calibrate.py")
calibration = importlib.util.module_from_spec(spec)
spec.loader.exec_module(calibration)


def tree_graph(r):
    adj = defaultdict(dict)
    def edge(a, b):
        adj[a][b] = adj[b][a] = Q(1)
    for p in range(r):
        edge(("v", p), ("v", p + 1))
        edge(("v", p), ("c", p))
        for side in range(2):
            edge(("c", p), ("b", p, side))
            for bit in range(2):
                edge(("b", p, side), f"c{p}_{2 * side + bit}")
    edge(("v", r), "x")
    edge(("v", r), "y")
    # Root has degree two; every other unlabelled vertex has degree three.
    assert len(adj[("v", 0)]) == 2
    assert all(len(v) == 3 for k, v in adj.items()
               if not isinstance(k, str) and k != ("v", 0))
    assert sum(len(v) for v in adj.values()) // 2 == len(adj) - 1
    taxa = [f"c{p}_{i}" for p in range(r) for i in range(4)] + ["x", "y"]
    assert all(len(adj[a]) == 1 for a in taxa)
    d = {}
    for a in taxa:
        queue = deque([(a, None, Q(0))])
        while queue:
            v, parent, distance = queue.popleft()
            if isinstance(v, str):
                d[a, v] = distance
            queue.extend((u, v, distance + length) for u, length in adj[v].items() if u != parent)
    return taxa, d


def panels(r):
    cores = [[f"c{p}_{i}" for i in range(4)] for p in range(r)]
    return [sum(cores, [])] + [c + ["x", "y"] for c in cores]


def observed(panel_list):
    by_pair = defaultdict(list)
    for g, taxa in enumerate(panel_list):
        for pair in combinations(sorted(taxa), 2):
            by_pair[pair].append(g)
    return by_pair


def original_system(panel_list, source):
    k = len(panel_list)
    variables = [("alpha", g) for g in range(k)]
    variables += [(g, a) for g, taxa in enumerate(panel_list) for a in taxa]
    index = {key: i for i, key in enumerate(variables)}
    rows = []
    def row(values):
        out = [Q(0)] * len(variables)
        for key, val in values:
            out[index[key]] += val
        rows.append(out)
    for (a, b), genes in observed(panel_list).items():
        g = genes[0]
        for h in genes[1:]:
            row([(("alpha", g), source[g][a, b]), (("alpha", h), -source[h][a, b]),
                 ((g, a), 1), ((g, b), 1), ((h, a), -1), ((h, b), -1)])
    row([(("alpha", g), 1) for g in range(k)])
    taxa = sorted(set(sum(panel_list, [])))
    for a in taxa:
        row([((g, a), 1) for g in range(k) if a in panel_list[g]])
    for g, taxa_g in enumerate(panel_list):
        row([((g, a), 1) for a in taxa_g])
    return sp.Matrix(rows), index


def deform(panel_list, source, alpha, t):
    def off(g, a):
        if g == 0 or a not in ("x", "y"):
            return Q(0)
        return t[g - 1] * (1 if a == "x" else -1)
    return [{(a, b): (Q(0) if a == b else alpha[g] * source[g][a, b] + off(g, a) + off(g, b))
             for a in taxa for b in taxa}
            for g, taxa in enumerate(panel_list)]


def sdm_score(panel_list, matrices, weights):
    total = Q(0)
    mean = {}
    for (a, b), genes in observed(panel_list).items():
        W = sum(weights[g] for g in genes)
        avg = sum(weights[g] * matrices[g][a, b] for g in genes) / W
        mean[a, b] = mean[b, a] = avg
        total += sum(weights[g] * (matrices[g][a, b] - avg) ** 2 for g in genes)
    for a in set(sum(panel_list, [])):
        mean[a, a] = Q(0)
    return total, mean


def metric(d, taxa):
    return (all(d[a, a] == 0 for a in taxa)
            and all(d[a, b] == d[b, a] and d[a, b] > 0 for a, b in combinations(taxa, 2))
            and all(d[a, c] <= d[a, b] + d[b, c] for a, b, c in product(taxa, repeat=3)))


def record(taxa, d):
    return {"taxa": taxa, "distances": [[str(d[a, b]) for b in taxa] for a in taxa]}


def noisy_invariance_check():
    _, d = tree_graph(2)
    panel_list = panels(2)
    source = [{(a, b): d[a, b] for a in part for b in part} for part in panel_list]
    # These changes break proportional overlap compatibility in two ways.
    source[1]["c0_0", "c0_1"] += Q(1, 3)
    source[1]["c0_1", "c0_0"] += Q(1, 3)
    source[2]["x", "y"] += Q(1, 5)
    source[2]["y", "x"] += Q(1, 5)
    weights = [Q(2), Q(3), Q(5)]
    baseline = deform(panel_list, source, [Q(1)] * 3, [Q(0), Q(0)])
    shifted = deform(panel_list, source, [Q(1)] * 3, [Q(3, 7), -Q(3, 7)])
    before, _ = sdm_score(panel_list, baseline, weights)
    after, _ = sdm_score(panel_list, shifted, weights)
    assert before == after == Q(5, 24)
    for pair, genes in observed(panel_list).items():
        if len(genes) > 1:
            assert all(baseline[g][pair] == shifted[g][pair] for g in genes)
    assert baseline[1]["x", "c0_0"] != shifted[1]["x", "c0_0"]
    return {"original_weighted_score_before": str(before),
            "original_weighted_score_after": str(after),
            "every_repeated_value_unchanged": True,
            "unrepeated_distances_changed": True}


def main():
    report = {"arithmetic": "exact fractions and rational matrix ranks", "cases": []}
    for r in range(2, 9):
        taxa, d = tree_graph(r)
        panel_list = panels(r)
        theta = [Q(g + 2, g + 1) for g in range(r + 1)]
        source = [{(a, b): theta[g] * d[a, b] for a in part for b in part}
                  for g, part in enumerate(panel_list)]
        c = Q(r + 1) / sum(1 / v for v in theta)
        alpha = [c / v for v in theta]
        assert sum(alpha) == r + 1
        weights = [Q((g + 1) ** 2 + 1) for g in range(r + 1)]
        t = [c * Q(1, 4), -c * Q(1, 4)] + [Q(0)] * (r - 2)
        matrices = deform(panel_list, source, alpha, t)
        score, mean = sdm_score(panel_list, matrices, weights)
        assert score == 0 and metric(mean, taxa)
        # Every transformed source remains a positive tree metric: its only
        # adjusted pendant lengths are c +/- c/4.
        assert min(c + v for v in t) > 0 and min(c - v for v in t) > 0
        a, b = "c0_0", "c1_0"
        sums = sorted([mean["x", "y"] + mean[a, b],
                       mean["x", a] + mean["y", b],
                       mean["x", b] + mean["y", a]])
        assert sums[2] > sums[1]
        obs = observed(panel_list)
        count = sum(len(gs) - 1 for gs in obs.values()) + len(taxa) - sum(map(len, panel_list))
        assert count == r + 1
        assert len(obs) == len(taxa) * (len(taxa) - 1) // 2
        # The generic solver derives factors without receiving theta.
        data = {"satellites": ["x", "y"], "hub": record(panel_list[0], source[0]),
                "spokes": [dict(record(panel_list[g], source[g]), core=panel_list[g][:4])
                           for g in range(1, r + 1)]}
        result = calibration.calibrate(data)
        assert list(map(Q, result["rate_factors"])) == alpha
        assert all(Q(result["distances"][i][j]) == c * d[a, b]
                   for i, a in enumerate(result["taxa"]) for j, b in enumerate(result["taxa"]))
        rank = None
        if r <= 6:
            A, index = original_system(panel_list, source)
            rank = A.rank()
            assert A.cols - rank == r - 1
            for p in range(1, r):
                vector = [Q(0)] * A.cols
                for key, value in [((p + 1, "x"), 1), ((p + 1, "y"), -1),
                                   ((1, "x"), -1), ((1, "y"), 1)]:
                    vector[index[key]] = value
                assert A * sp.Matrix(vector) == sp.zeros(A.rows, 1)
        report["cases"].append({"spokes": r, "taxa": len(taxa), "count_slack": count,
                                "kernel_dimension": r - 1, "rank": rank,
                                "weighted_score": "0", "output_is_metric": True,
                                "output_is_additive": False, "calibration_recovers_tree": True})
        if r == 2:
            (ROOT / "checks/example-input.json").write_text(json.dumps(data, indent=2) + "\n")
            (ROOT / "checks/example-output.json").write_text(json.dumps(result, indent=2) + "\n")
    # Independent finite rational certificates corresponding to Metric.lean.
    taxa, d = tree_graph(2)
    panel_list = panels(2)
    source = [{(a, b): d[a, b] for a in part for b in part} for part in panel_list]
    for eps in [Q(0), Q(1, 1000), Q(1, 2), Q(1)]:
        score, mean = sdm_score(panel_list, deform(panel_list, source, [Q(1)] * 3,
                                                     [eps, -eps]), [Q(1), Q(2), Q(7)])
        assert score == 0 and metric(mean, taxa)
    report["finite_metric_certificates"] = ["0", "1/1000", "1/2", "1"]
    report["nonproportional_noisy_input"] = noisy_invariance_check()
    (ROOT / "checks/results.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
