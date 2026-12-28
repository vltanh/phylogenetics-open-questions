#!/usr/bin/env python3
"""Independent finite checks of the certificate implementation, not a proof."""
from fractions import Fraction as Q
from itertools import product
import json
import math
from pathlib import Path
import random

from certificate import certify, covariance, distances, inverse, matmul, mst, tree_paths

HERE = Path(__file__).resolve().parent


def determinant(a):
    a = [row[:] for row in a]
    det = Q(1)
    for j in range(len(a)):
        pivot = next((i for i in range(j, len(a)) if a[i][j]), None)
        if pivot is None:
            return Q(0)
        if pivot != j:
            a[j], a[pivot] = a[pivot], a[j]
            det = -det
        x = a[j][j]
        det *= x
        for i in range(j + 1, len(a)):
            scale = a[i][j] / x
            a[i] = [u - scale * v for u, v in zip(a[i], a[j])]
    return det


def logq(x):
    return math.log(x.numerator) - math.log(x.denominator)


def score(data, edges, root=0):
    n, d = len(data), len(data) - 1
    paths = tree_paths(edges, n)
    R = [[Q(0) for _ in range(n)] for _ in range(n)]
    for (i, j), path in paths.items():
        R[i][j] = R[j][i] = sum((edges[k][2] for k in path), Q(0))
    Sigma = covariance(R, root)
    K = inverse(Sigma)
    S = covariance(distances(data), root)
    return -logq(determinant(Sigma)) - float(sum(matmul(S, K)[i][i] for i in range(d)))


def prufer_tree(seq, n):
    degree = [1] * n
    for u in seq:
        degree[u] += 1
    edges = []
    for u in seq:
        leaf = next(i for i, k in enumerate(degree) if k == 1)
        edges.append((u, leaf))
        degree[u] -= 1
        degree[leaf] -= 1
    edges.append(tuple(i for i, k in enumerate(degree) if k == 1))
    return edges


def main():
    examples = [json.loads((HERE / name).read_text()) for name in
                ("example_branching.json", "example_latent.json", "example_packing.json")]
    outputs = [certify(x) for x in examples]
    assert outputs[0]["normalized_ratio"] == "1"
    assert outputs[0]["exact_global_optimum_after_rescaling"]
    assert outputs[1]["linear_cost_c"] == "88/27"
    assert outputs[1]["normalized_ratio"] == "44/27"
    assert outputs[2]["maximum_resistance_ratio_rho"] == "9/5"
    assert outputs[2]["packing"]["product_ratio"] == "81/25"
    invariances = 0
    for payload, expected in zip(examples, outputs):
        for root in range(4):
            out = certify(payload, root=root)
            for key in ("linear_cost_c", "maximum_resistance_ratio_rho", "normalized_ratio"):
                assert out[key] == expected[key]
            invariances += 1
        shifted = dict(payload, data=[[Q(str(a)) + (13 if j == 0 else -7)
                                      for j, a in enumerate(row)] for row in payload["data"]])
        assert certify(shifted)["normalized_ratio"] == expected["normalized_ratio"]
    # Exhaust all 4^(4-2)=16 observed labelled trees for both independent datasets.
    observed_comparisons = 0
    for payload in (examples[0], examples[2]):
        data = [[Q(x) for x in row] for row in payload["data"]]
        D = distances(data)
        best_product = math.prod(t for _, _, t in mst(D))
        candidate = score(data, mst(D))
        cert = certify(payload)
        upper = min(cert["log_likelihood_gap_upper_bound_display"],
                    cert["packing"]["log_likelihood_gap_upper_bound_display"])
        for seq in product(range(4), repeat=2):
            edges = [(u, v, D[u][v]) for u, v in prufer_tree(seq, 4)]
            assert math.prod(t for _, _, t in edges) >= best_product
            assert score(data, edges) - candidate <= upper + 1e-12
            observed_comparisons += 1
    # Independent latent topologies and variances; compare direct Gaussian objectives.
    rng = random.Random(1973)
    latent_comparisons = 0
    for payload in examples:
        data = [[Q(str(x)) for x in row] for row in payload["data"]]
        output = certify(payload)
        edges = [(i, j, Q(t)) for i, j, t in output["tree"]]
        scale = Q(output["variance_rescale_c_over_d"])
        baseline = score(data, [(i, j, scale * t) for i, j, t in edges])
        for _ in range(40):
            leaves = list(range(4)); rng.shuffle(leaves)
            topology = [(leaves[0], 4), (leaves[1], 4), (4, 5), (leaves[2], 5), (leaves[3], 5)]
            competitor = [(i, j, Q(rng.randint(1, 20), 8)) for i, j in topology]
            assert score(data, competitor) - baseline <= output["log_likelihood_gap_upper_bound_display"] + 1e-11
            latent_comparisons += 1
    # Reject unsupported degeneracy and malformed trees.
    rejected = 0
    for payload in ({"data": [[1], [1]]},
                    {"data": [[0], [1]], "tree": [[0, 1, 0]]},
                    {"data": [[0], [1], [2]], "tree": [[0, 1, 1]]},
                    {"data": [[0], [1]], "tree": [[0, 1, -1]]}):
        try:
            certify(payload)
        except ValueError:
            rejected += 1
        else:
            raise AssertionError("invalid input accepted")
    report = {"exact_example_checks": 3, "root_invariance_cases": invariances,
              "shift_invariance_cases": 3, "exhaustive_observed_tree_comparisons": observed_comparisons,
              "sampled_latent_tree_comparisons": latent_comparisons, "invalid_inputs_rejected": rejected,
              "scope": "exact implementation identities plus finite numerical objective comparisons; not a general proof"}
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
