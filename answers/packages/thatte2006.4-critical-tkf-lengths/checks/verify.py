#!/usr/bin/env python3
"""Independent exact checks of branching PGF jets and rooted reconstruction."""

from copy import deepcopy
from fractions import Fraction as F
import json
from pathlib import Path
import random
import re
import subprocess
import sys

from infer import reconstruct, sqrt_interval

ROOT = Path(__file__).resolve().parents[1]


def mul_jet(a, b):
    return [sum(a[j] * b[k - j] for j in range(k + 1)) for k in range(3)]


def conditional_pgf_moments(n, alpha, t):
    # f_t(1+h)=1+h+t*h^2+O(h^3); immigration=(1-t*h)^(-alpha).
    family = [F(1), F(1), t]
    result = [F(1), F(0), F(0)]
    for _ in range(n):
        result = mul_jet(result, family)
    result = mul_jet(result, [F(1), alpha * t, alpha * (alpha + 1) * t * t / 2])
    mean = result[1]
    second = 2 * result[2] + mean
    return mean, second - mean * mean


def build_tree(n, rng):
    parents, lengths, clusters = {}, {}, {}
    next_id = n

    def subtree(leaves):
        nonlocal next_id
        if len(leaves) == 1:
            node = leaves[0]
        else:
            node = next_id
            next_id += 1
            cut = rng.randrange(1, len(leaves))
            for block in (leaves[:cut], leaves[cut:]):
                child = subtree(block)
                parents[child] = node
                lengths[child] = F(rng.randrange(1, 9), rng.randrange(1, 6))
        clusters[node] = frozenset(leaves)
        return node

    root = subtree(list(range(n)))
    depth = {root: F(0)}

    def get_depth(node):
        if node not in depth:
            depth[node] = get_depth(parents[node]) + lengths[node]
        return depth[node]

    for node in clusters:
        get_depth(node)

    def ancestors(node):
        result = {node}
        while node in parents:
            node = parents[node]
            result.add(node)
        return result

    def lca(i, j):
        return max(ancestors(i) & ancestors(j), key=depth.get)

    return root, parents, lengths, clusters, depth, lca


def encode_case(n, alpha, seed):
    rng = random.Random(seed)
    root, parents, lengths, clusters, depth, lca = build_tree(n, rng)
    # A proper random root law, chosen independently of the process formulas.
    atoms = [(F(1, 3), 1), (F(2, 3), 4)]
    m0 = sum(w * k for w, k in atoms)
    v0 = sum(w * k * k for w, k in atoms) - m0 * m0

    def moments(t):
        components = [(w, *conditional_pgf_moments(k, alpha, t)) for w, k in atoms]
        mean = sum(w * m for w, m, v in components)
        variance = sum(w * (v + m * m) for w, m, v in components) - mean * mean
        return mean, variance

    m = [moments(depth[i])[0] for i in range(n)]
    v = [moments(depth[i])[1] for i in range(n)]
    c = [[moments(depth[lca(i, j)])[1] for j in range(n)] for i in range(n)]
    data = {"labels": [f"leaf_{i}" for i in range(n)], "alpha": str(alpha),
            "means": list(map(str, m)), "variances": list(map(str, v)),
            "covariance": [list(map(str, row)) for row in c]}
    truth = (root, parents, lengths, clusters, depth, lca, m0, v0)
    return data, truth


def contains(interval, value):
    return F(interval["lower"]) <= value <= F(interval["upper"])


def expect_rejection(data):
    try:
        reconstruct(data)
    except (ValueError, ZeroDivisionError):
        return
    raise AssertionError("invalid or unidentifiable input accepted")


def main():
    counts = {"pgf_moment_checks": 0, "tree_reconstructions": 0,
              "calibration_checks": 0, "sqrt_enclosures": 0, "input_rejections": 0}
    for n in (0, 1, 2, 9):
        for alpha in (F(0), F(1), F(3, 2)):
            for t in (F(0), F(1, 7), F(2), F(17, 3)):
                m, v = conditional_pgf_moments(n, alpha, t)
                assert m == n + alpha * t
                assert v == (2 * n + alpha) * t + alpha * t * t
                counts["pgf_moment_checks"] += 1
    for n in (2, 3, 5, 8, 17):
        for alpha in (F(0), F(1), F(3, 2)):
            data, truth = encode_case(n, alpha, 1000 + n)
            root, parents, lengths, clusters, depth, lca, m0, v0 = truth
            result = reconstruct(data, bits=40)
            assert contains(result["root_mean"], m0)
            assert F(result["root_variance"]) == v0
            by_cluster = {frozenset(node["leaves"]): node for node in result["nodes"]}
            expected = {frozenset(f"leaf_{i}" for i in s) for s in clusters.values()}
            assert set(by_cluster) == expected
            for node, cluster in clusters.items():
                obtained = by_cluster[frozenset(f"leaf_{i}" for i in cluster)]
                assert contains(obtained["height_from_first_branch"], depth[node])
                if node != root:
                    assert contains(obtained["edge_rate_time"], lengths[node])
            for entry in result["distances"]:
                i, j = [int(label.split("_")[1]) for label in entry["leaves"]]
                expected_distance = depth[i] + depth[j] - 2 * depth[lca(i, j)]
                assert contains(entry["rate_time"], expected_distance)
            counts["tree_reconstructions"] += 1
            if alpha and len(set(data["means"])) > 1:
                automatic = deepcopy(data)
                automatic["alpha"] = "auto"
                assert F(reconstruct(automatic)["alpha"]) == alpha
                counts["calibration_checks"] += 1
    for x in (F(0), F(1), F(2), F(1, 3), F(10**20 + 1), F(17, 999)):
        for bits in (5, 40, 100):
            lo, hi = sqrt_interval(x, bits)
            assert lo * lo <= x <= hi * hi and hi - lo <= F(1, 1 << bits)
            counts["sqrt_enclosures"] += 1
    good, _ = encode_case(5, F(1), 1005)
    bad_cases = []
    b = deepcopy(good); b["means"][0] = "-1"; bad_cases.append(b)
    b = deepcopy(good); b["variances"][0] = "-1"; bad_cases.append(b)
    b = deepcopy(good); b["covariance"][0][1] = "-1"; bad_cases.append(b)
    b = deepcopy(good); b["means"][0] = "10000"; bad_cases.append(b)
    b = deepcopy(good); b["alpha"] = "-1"; bad_cases.append(b)
    b = deepcopy(good); b["means"][0] = 1.5; bad_cases.append(b)
    zero, _ = encode_case(3, F(0), 1003)
    b = deepcopy(zero); b["alpha"] = "auto"; bad_cases.append(b)
    b = deepcopy(zero); b["means"] = ["0"] * 3; bad_cases.append(b)
    for data in bad_cases:
        expect_rejection(data)
        counts["input_rejections"] += 1
    subprocess.run([sys.executable, str(ROOT / "lean/scripts/sync_challenge.py"), "--check"], check=True)
    proof_paths = list((ROOT / "lean/CriticalTKF").glob("*.lean")) + [ROOT / "lean/palomar/CriticalTKF/Solution.lean"]
    for path in proof_paths:
        text = re.sub(r"/\*[\s\S]*?\*/|--[^\n]*", "", path.read_text())
        assert not re.search(r"\b(sorry|admit|axiom|unsafe)\b", text), path
    example, _ = encode_case(4, F(1), 1004)
    (ROOT / "checks/example.json").write_text(json.dumps(example, indent=2) + "\n")
    (ROOT / "checks/example_result.json").write_text(json.dumps(reconstruct(example), indent=2) + "\n")
    results = {"status": "passed", **counts, "source_targets": 15,
               "lean_compilation": "not run by this script",
               "palomar_comparator": "not run by this script",
               "formal_refinement_of_python": "not provided"}
    (ROOT / "checks/results.json").write_text(json.dumps(results, indent=2) + "\n")
    print(json.dumps(results, indent=2))


if __name__ == "__main__":
    main()
