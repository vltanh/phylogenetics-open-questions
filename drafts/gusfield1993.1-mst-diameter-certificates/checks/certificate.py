#!/usr/bin/env python3
"""Exact rational MST/diameter and residual-cut certificates.

Input JSON: {"matrix": [[0, ...], ...], "cuts": [{"side": [0, 2], "weight": "1/3"}]}
Alternatively use {"strings": ["AC", "AG", ...]} for unit indels (substitution cost 2).
All reported bounds are recomputed with Fraction and checked inequalities.
Optional --optimize uses SciPy only to propose cut weights. Numerical LP results
are not trusted: weights are rationalized, repaired if needed, and checked exactly.
"""
from __future__ import annotations

import argparse
import json
from fractions import Fraction
from pathlib import Path


def indel_distance(a, b):
    row = list(range(len(b) + 1))
    for i, x in enumerate(a, 1):
        new = [i]
        for j, y in enumerate(b, 1):
            new.append(min(row[j] + 1, new[-1] + 1, row[j - 1] + 2 * (x != y)))
        row = new
    return row[-1]


def matrix_from_strings(strings):
    return [[Fraction(indel_distance(x, y)) for y in strings] for x in strings]


def validate_metric(d):
    n = len(d)
    if not n or any(len(row) != n for row in d):
        raise ValueError("A nonempty square distance matrix is required.")
    for i in range(n):
        if d[i][i] != 0:
            raise ValueError("Diagonal distances must be zero.")
        for j in range(n):
            if d[i][j] < 0 or d[i][j] != d[j][i]:
                raise ValueError("Distances must be symmetric and nonnegative.")
            for k in range(n):
                if d[i][k] > d[i][j] + d[j][k]:
                    raise ValueError(f"Triangle inequality fails at {(i, j, k)}.")


def mst(d):
    """Prim on a complete weighted graph; also valid for nonmetric residuals."""
    n = len(d)
    inside = {0}
    key = {j: (d[0][j], 0) for j in range(1, n)}
    edges = []
    total = d[0][0] * 0
    while key:
        j = min(key, key=lambda v: (key[v][0], key[v][1], v))
        cost, parent = key.pop(j)
        edges.append((parent, j))
        total += cost
        inside.add(j)
        for v in key:
            if (d[j][v], j) < key[v]:
                key[v] = (d[j][v], j)
    return total, edges


def diameter(d):
    n = len(d)
    value, i, j = max((d[i][j], -i, -j) for i in range(n) for j in range(n))
    return value, (-i, -j)


def cut_matrix(n, sides, weights):
    return [[sum((w for s, w in zip(sides, weights) if (i in s) != (j in s)), Fraction())
             for j in range(n)] for i in range(n)]


def validate_cuts(d, sides, weights):
    n = len(d)
    if len(sides) != len(weights):
        raise ValueError("Each cut needs one weight.")
    for s, w in zip(sides, weights):
        if not s or len(s) == n or not s <= set(range(n)):
            raise ValueError("Each cut must be a nontrivial subset of terminal indices.")
        if w < 0:
            raise ValueError("Cut weights must be nonnegative.")
    c = cut_matrix(n, sides, weights)
    for i in range(n):
        for j in range(n):
            if c[i][j] > d[i][j]:
                raise ValueError(f"Cut sum exceeds original distance at {(i, j)}.")
    return c


def certify(d, sides=(), weights=()):
    validate_metric(d)
    c = validate_cuts(d, sides, weights)
    M, original_edges = mst(d)
    D, original_pair = diameter(d)
    r = [[d[i][j] - c[i][j] for j in range(len(d))] for i in range(len(d))]
    N, residual_edges = mst(r)
    R, residual_pair = diameter(r)
    base = (M + D) / 2
    cut = sum(weights, Fraction()) + (N + R) / 2
    best = max(base, cut)
    assert 0 <= best <= M
    return {
        "terminal_count": len(d), "mst": M, "diameter": D,
        "mst_edges": original_edges, "diameter_endpoints": original_pair,
        "base_lower_bound": base, "cut_lower_bound": cut,
        "best_lower_bound": best,
        "mst_approximation_ratio_upper": M / best if best else None,
        "mst_certified_optimal": best == M,
        "residual_mst": N, "residual_diameter": R,
        "residual_edges": residual_edges, "residual_endpoints": residual_pair,
        "cut_weight_sum": sum(weights, Fraction()),
        "cuts": [{"side": sorted(s), "weight": w} for s, w in zip(sides, weights)],
    }


def propose_weights(d, sides, max_iterations=100, denominator=10**9):
    """Solve a fixed-endpoint finite-cut LP by MST separation, then verify.

The iteration cap and floating solver mean LP optimality is not claimed. They
affect strength only; exact feasibility checking protects the reported bound.
"""
    from scipy.optimize import linprog

    n, m = len(d), len(sides)
    if not m:
        return [], {"iterations": 0, "status": "no cuts"}
    _, (a, b) = diameter(d)
    objective = [-(2 - int((a in s) != (b in s))) for s in sides] + [-1]
    A, bounds = [], []
    for i in range(n):
        for j in range(i + 1, n):
            A.append([int((i in s) != (j in s)) for s in sides] + [0])
            bounds.append(float(d[i][j]))
    _, first_tree = mst(d)
    seen = set()

    def add_tree(edges):
        key = tuple(sorted(tuple(sorted(e)) for e in edges))
        if key in seen:
            return False
        seen.add(key)
        A.append([sum((i in s) != (j in s) for i, j in edges) for s in sides] + [1])
        bounds.append(float(sum((d[i][j] for i, j in edges), Fraction())))
        return True

    add_tree(first_tree)
    status = "iteration limit"
    result = None
    for it in range(1, max_iterations + 1):
        result = linprog(objective, A_ub=A, b_ub=bounds, bounds=[(0, None)] * (m + 1), method="highs")
        if not result.success:
            raise RuntimeError(f"LP proposal failed: {result.message}")
        proposed = result.x[:m]
        r = [[float(d[i][j]) - sum(w for s, w in zip(sides, proposed)
                                  if (i in s) != (j in s)) for j in range(n)] for i in range(n)]
        value, edges = mst(r)
        if result.x[m] <= value + 1e-8:
            status = "numerical separation satisfied; exact certificate rechecked"
            break
        if not add_tree(edges):
            status = "repeated separating tree; exact certificate rechecked"
            break
    import math
    weights = [Fraction(max(0, math.floor(float(x) * denominator)), denominator) for x in result.x[:m]]
    c = cut_matrix(n, sides, weights)
    scale = min([Fraction(1)] + [d[i][j] / c[i][j] for i in range(n) for j in range(n)
                                if c[i][j] > d[i][j]])
    weights = [w * scale for w in weights]
    validate_cuts(d, sides, weights)
    return weights, {"iterations": it, "status": status, "repair_scale": scale,
                     "optimized_endpoints": [a, b], "lp_optimality_claimed": False}


def jsonable(x):
    if isinstance(x, Fraction):
        return str(x)
    if isinstance(x, dict):
        return {k: jsonable(v) for k, v in x.items()}
    if isinstance(x, (list, tuple)):
        return [jsonable(v) for v in x]
    return x


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    parser.add_argument("--optimize", action="store_true", help="Propose weights for the supplied cut family using SciPy")
    parser.add_argument("--singleton-cuts", action="store_true", help="Use one singleton cut per terminal, a linear-size family")
    args = parser.parse_args()
    data = json.loads(args.input.read_text())
    if "strings" in data:
        d = matrix_from_strings(data["strings"])
    else:
        d = [[Fraction(str(v)) for v in row] for row in data["matrix"]]
    validate_metric(d)
    cuts = data.get("cuts", [])
    if args.singleton_cuts:
        cuts = [{"side": [i], "weight": 0} for i in range(len(d))] if len(d) > 1 else []
    sides = [set(x["side"]) for x in cuts]
    weights = [Fraction(str(x.get("weight", 0))) for x in cuts]
    validate_cuts(d, sides, [Fraction() for _ in sides])
    proposal = None
    if args.optimize:
        weights, proposal = propose_weights(d, sides)
    output = certify(d, sides, weights)
    if proposal:
        output["weight_proposal"] = proposal
    print(json.dumps(jsonable(output), indent=2))


if __name__ == "__main__":
    main()
