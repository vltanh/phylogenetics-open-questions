#!/usr/bin/env python3
"""Exact rational global certificates for Brownian contrast likelihood.

Input: {"data": [[...], ...], "tree": [[u,v,variance], ...]}.
Taxa are nodes 0,...,N-1; extra nonnegative integer nodes are latent. Omit
"tree" for an observed-taxon MST with fitted edge variances. Decimal JSON
numbers and strings such as "1/3" are read as exact rational values.

All acceptance decisions are rational. Floating logarithms are display only.
This certifies a global upper bound through a larger precision cone; failure
of exactness does not prove that a candidate fails to maximize tree likelihood.
"""
from __future__ import annotations

import argparse
from fractions import Fraction as Q
import json
import math
from pathlib import Path


def q(x):
    if isinstance(x, bool):
        raise ValueError("boolean is not a numeric datum")
    return Q(str(x))


def matmul(a, b):
    return [[sum((a[i][k] * b[k][j] for k in range(len(b))), Q(0))
             for j in range(len(b[0]))] for i in range(len(a))]


def transpose(a):
    return list(map(list, zip(*a)))


def inverse(a):
    n = len(a)
    aug = [row[:] + [Q(i == j) for j in range(n)] for i, row in enumerate(a)]
    for j in range(n):
        pivot = next((i for i in range(j, n) if aug[i][j]), None)
        if pivot is None:
            raise ValueError("candidate contrast covariance is singular")
        aug[j], aug[pivot] = aug[pivot], aug[j]
        scale = aug[j][j]
        aug[j] = [z / scale for z in aug[j]]
        for i in range(n):
            if i != j:
                factor = aug[i][j]
                aug[i] = [x - factor * y for x, y in zip(aug[i], aug[j])]
    return [row[n:] for row in aug]


def positive_definite(a):
    """Exact LDL elimination; also rejects nonsymmetric matrices."""
    if a != transpose(a):
        return False
    b = [row[:] for row in a]
    for k in range(len(b)):
        pivot = b[k][k]
        if pivot <= 0:
            return False
        for i in range(k + 1, len(b)):
            for j in range(k + 1, len(b)):
                b[i][j] -= b[i][k] * b[k][j] / pivot
    return True


def distances(data):
    n, m = len(data), len(data[0])
    return [[sum(((data[i][s] - data[j][s]) ** 2 for s in range(m)), Q(0)) / m
             for j in range(n)] for i in range(n)]


def mst(D):
    n = len(D)
    parent = list(range(n))
    def find(a):
        while parent[a] != a:
            parent[a] = parent[parent[a]]
            a = parent[a]
        return a
    result = []
    for cost, i, j in sorted((D[i][j], i, j) for i in range(n) for j in range(i)):
        a, b = find(i), find(j)
        if a != b:
            parent[a] = b
            result.append((i, j, cost))
    return result


def tree_paths(edges, n):
    nodes = set(range(n))
    adj = {}
    for k, (i, j, t) in enumerate(edges):
        if isinstance(i, bool) or isinstance(j, bool) or not isinstance(i, int) or not isinstance(j, int):
            raise ValueError("tree node labels must be nonnegative integers")
        if min(i, j) < 0 or i == j or t < 0:
            raise ValueError("tree edges require distinct nonnegative nodes and nonnegative variance")
        nodes.update((i, j))
        adj.setdefault(i, []).append((j, k))
        adj.setdefault(j, []).append((i, k))
    if len(edges) != len(nodes) - 1:
        raise ValueError("candidate graph is not a tree")
    seen = set()
    stack = [0]
    while stack:
        u = stack.pop()
        if u not in seen:
            seen.add(u)
            stack.extend(v for v, _ in adj.get(u, []))
    if seen != nodes:
        raise ValueError("candidate graph is disconnected")
    paths = {}
    for root in range(n):
        stack = [(root, -1, ())]
        while stack:
            u, prev, path = stack.pop()
            if u < root:
                paths[root, u] = path
            stack.extend((v, u, path + (k,)) for v, k in adj.get(u, []) if v != prev)
    return paths


def covariance(R, root):
    taxa = [i for i in range(len(R)) if i != root]
    return [[(R[i][root] + R[j][root] - R[i][j]) / 2 for j in taxa] for i in taxa]


def precision_atoms(K, root, n):
    """Reconstruct the grounded complete-graph precision cone exactly."""
    taxa = [i for i in range(n) if i != root]
    weights = {}
    for a, i in enumerate(taxa):
        weights[tuple(sorted((root, i)))] = sum(K[a], Q(0))
        for b in range(a):
            weights[tuple(sorted((i, taxa[b])))] = -K[a][b]
    if any(w < 0 for w in weights.values()):
        raise ValueError("candidate inverse is outside the certified precision cone")
    rebuilt = [[Q(0) for _ in taxa] for _ in taxa]
    index = {i: a for a, i in enumerate(taxa)}
    for (i, j), w in weights.items():
        for z in (i, j):
            if z != root:
                rebuilt[index[z]][index[z]] += w
        if i != root and j != root:
            rebuilt[index[i]][index[j]] -= w
            rebuilt[index[j]][index[i]] -= w
    assert rebuilt == K, "atomic reconstruction mismatch"
    return weights


def improve_packing(D, edges, paths, rho, sweeps):
    y = [t / rho for _, _, t in edges]
    for _ in range(sweeps):
        changed = False
        for e in range(len(edges)):
            upper = min(D[i][j] - sum((y[k] for k in p if k != e), Q(0))
                        for (i, j), p in paths.items() if e in p)
            assert upper >= y[e] > 0
            changed |= upper > y[e]
            y[e] = upper
        if not changed:
            break
    assert all(sum((y[k] for k in p), Q(0)) <= D[i][j]
               for (i, j), p in paths.items())
    return y


def certify(payload, root=0, packing_sweeps=2):
    raw = payload.get("data")
    if not isinstance(raw, list) or len(raw) < 2 or not raw[0]:
        raise ValueError("data needs at least two taxa and one independent character")
    data = [[q(x) for x in row] for row in raw]
    n, m = len(data), len(data[0])
    if any(len(row) != m for row in data):
        raise ValueError("data rows must have equal length")
    if not 0 <= root < n:
        raise ValueError("reference taxon is out of range")
    if packing_sweeps < 0:
        raise ValueError("packing sweeps must be nonnegative")
    d = n - 1
    D = distances(data)
    if any(D[i][j] <= 0 for i in range(n) for j in range(i)):
        raise ValueError("distinct taxa have identical character vectors; positive pair costs are required")
    default_tree = "tree" not in payload
    edges = (mst(D) if default_tree else [(a, b, q(t)) for a, b, t in payload["tree"]])
    paths = tree_paths(edges, n)
    R = [[Q(0) for _ in range(n)] for _ in range(n)]
    for (i, j), p in paths.items():
        R[i][j] = R[j][i] = sum((edges[k][2] for k in p), Q(0))
    Sigma = covariance(R, root)
    if not positive_definite(Sigma):
        raise ValueError("candidate observed contrast covariance must be positive definite")
    K = inverse(Sigma)
    weights = precision_atoms(K, root, n)
    c = sum((w * D[i][j] for (i, j), w in weights.items()), Q(0))
    S = covariance(D, root)
    assert c == sum(matmul(S, K)[i][i] for i in range(d))
    rho = max(R[i][j] / D[i][j] for i in range(n) for j in range(i))
    ratio = c * rho / d
    if c <= 0 or ratio < 1:
        raise AssertionError("invalid certificate: nonpositive cost or normalized ratio below one")
    output = {
        "status": "Partial: global certificate, not a complete topology-search algorithm",
        "taxa": n, "characters": m, "contrast_dimension": d,
        "reference_taxon": root,
        "candidate": "fitted observed-taxon MST" if default_tree else "supplied latent/observed tree",
        "tree": [[i, j, str(t)] for i, j, t in edges],
        "linear_cost_c": str(c), "maximum_resistance_ratio_rho": str(rho),
        "variance_rescale_c_over_d": str(c / d),
        "normalized_ratio": str(ratio),
        "exact_global_optimum_after_rescaling": ratio == 1,
        "log_likelihood_gap_upper_bound_exact": f"({m*d}/2) * log({ratio})",
        "log_likelihood_gap_upper_bound_display": m * d / 2 * (math.log(ratio.numerator) - math.log(ratio.denominator)),
        "arithmetic": "rational acceptance; logarithm display is not interval-certified",
    }
    if default_tree:
        assert c == d and 1 <= rho <= d
        y = improve_packing(D, edges, paths, rho, packing_sweeps)
        product = math.prod((t / y[k] for k, (_, _, t) in enumerate(edges)), start=Q(1))
        scalar_product = rho ** d
        assert 1 <= product <= scalar_product
        output["packing"] = {
            "dual_edge_variances": [str(z) for z in y],
            "sweeps_limit": packing_sweeps,
            "product_ratio": str(product),
            "exact_global_optimum": product == 1,
            "log_likelihood_gap_upper_bound_exact": f"({m}/2) * log({product})",
            "log_likelihood_gap_upper_bound_display": m / 2 * (math.log(product.numerator) - math.log(product.denominator)),
            "optimal_packing_claimed": False,
        }
    return output


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    parser.add_argument("--root", type=int, default=0)
    parser.add_argument("--packing-sweeps", type=int, default=2)
    args = parser.parse_args()
    try:
        payload = json.loads(args.input.read_text(), parse_float=str)
        output = certify(payload, args.root, args.packing_sweeps)
    except (ValueError, KeyError, TypeError, ArithmeticError) as err:
        parser.error(str(err))
    print(json.dumps(output, indent=2))


if __name__ == "__main__":
    main()
