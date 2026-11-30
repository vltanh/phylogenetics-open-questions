#!/usr/bin/env python3
"""BHV centroid prototype: a finite orthant cover and one SOCP per orthant.

Input JSON: taxa, mode (rooted/unrooted), and a nonempty sample. Each sample
entry has a positive rational weight and an edges list; each edge has side
(taxon labels) and a positive rational length. Omitted axes have length zero.
An optional cover lists split sides forming a vertex cover of the union's
incompatibility graph. Otherwise a minimum cover is found by branching.

CVXPY/Clarabel solves the conic programs numerically. Every returned tree also
has an EXACT RATIONAL FEASIBLE UPPER certificate, repaired after rounding.
This certificate bounds its squared-distance objective. It does not certify
the numerical solver's global optimality gap. Nothing here is extracted Lean.

  python mean_socp.py example.json > result.json
  python mean_socp.py example.json --check result.json

The independent replay mode needs only the Python standard library.
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
import json
import math
from pathlib import Path
from typing import Any


def rational(value: Any) -> Fraction:
    if isinstance(value, bool) or not isinstance(value, (str, int, Fraction)):
        raise ValueError("Use integer or rational-string lengths and weights")
    try:
        return Fraction(value)
    except (ValueError, ZeroDivisionError) as exc:
        raise ValueError("Invalid rational number") from exc


@dataclass
class Data:
    taxa: list[str]
    mode: str
    axes: tuple[int, ...]
    trees: list[dict[int, Fraction]]
    weights: list[Fraction]
    conflicts: frozenset[tuple[int, int]]
    supplied_cover: frozenset[int] | None

    def side(self, axis: int) -> list[str]:
        mask = self.axes[axis]
        return [t for i, t in enumerate(self.taxa) if mask & (1 << i)]


def prepare(problem: dict[str, Any]) -> Data:
    taxa = problem.get("taxa")
    if (not isinstance(taxa, list) or len(taxa) < 2
            or not all(isinstance(t, str) for t in taxa)
            or len(set(taxa)) != len(taxa)):
        raise ValueError("taxa must contain at least two distinct string labels")
    mode = problem.get("mode", "unrooted")
    if mode not in ("rooted", "unrooted"):
        raise ValueError("mode must be rooted or unrooted")
    bits = {t: 1 << i for i, t in enumerate(taxa)}
    full = (1 << len(taxa)) - 1

    def mask(side: Any) -> int:
        if (not isinstance(side, list) or not all(isinstance(t, str) for t in side)
                or len(set(side)) != len(side) or any(t not in bits for t in side)):
            raise ValueError("Each side must list distinct known taxa")
        value = sum(bits[t] for t in side)
        if value in (0, full):
            raise ValueError("Split sides must be nonempty and proper")
        return min(value, full ^ value) if mode == "unrooted" else value

    def compatible(a: int, b: int) -> bool:
        if mode == "rooted":
            return (a & b) in (0, a, b)
        return any(v == 0 for v in
                   (a & b, a & (full ^ b), (full ^ a) & b,
                    (full ^ a) & (full ^ b)))

    sample = problem.get("sample")
    if not isinstance(sample, list) or not sample:
        raise ValueError("sample must be a nonempty list")
    masked, weights = [], []
    for entry in sample:
        if not isinstance(entry, dict) or not isinstance(entry.get("edges"), list):
            raise ValueError("Each sample entry needs an edges list")
        weight = rational(entry.get("weight", 1))
        if weight <= 0:
            raise ValueError("Sample weights must be positive")
        tree: dict[int, Fraction] = {}
        for edge in entry["edges"]:
            if not isinstance(edge, dict):
                raise ValueError("Each edge must be an object")
            axis, length = mask(edge.get("side")), rational(edge.get("length"))
            if axis in tree or length <= 0:
                raise ValueError("No duplicate axes; omit zero-length edges")
            tree[axis] = length
        if any(not compatible(a, b) for a, b in combinations(tree, 2)):
            raise ValueError("A sample tree has incompatible axes")
        masked.append(tree)
        weights.append(weight)
    axes = tuple(sorted({a for tree in masked for a in tree}))
    index = {a: i for i, a in enumerate(axes)}
    trees = [{index[a]: length for a, length in tree.items()} for tree in masked]
    conflicts = frozenset((i, j) for i, j in combinations(range(len(axes)), 2)
                          if not compatible(axes[i], axes[j]))
    supplied = None
    if "cover" in problem:
        if not isinstance(problem["cover"], list):
            raise ValueError("cover must be a list of split sides")
        masks = [mask(side) for side in problem["cover"]]
        if len(set(masks)) != len(masks) or any(a not in index for a in masks):
            raise ValueError("The cover must list distinct axes from the sample")
        supplied = frozenset(index[a] for a in masks)
        if any(i not in supplied and j not in supplied for i, j in conflicts):
            raise ValueError("The supplied set does not cover every conflict")
    return Data(taxa, mode, axes, trees, weights, conflicts, supplied)


def minimum_cover(edges: frozenset[tuple[int, int]], max_size: int = 20) -> frozenset[int]:
    """Exact branching reference; exponential in the minimum cover size."""
    @lru_cache(maxsize=None)
    def solve(remaining: frozenset[tuple[int, int]], budget: int) -> frozenset[int] | None:
        if not remaining:
            return frozenset()
        if budget == 0:
            return None
        used, matching = set(), 0
        for i, j in sorted(remaining):
            if i not in used and j not in used:
                used.update((i, j))
                matching += 1
        if matching > budget:
            return None
        a, b = min(remaining)
        left = solve(frozenset(e for e in remaining if a not in e), budget - 1)
        if left is not None:
            return left | {a}
        right = solve(frozenset(e for e in remaining if b not in e), budget - 1)
        return None if right is None else right | {b}
    for budget in range(max_size + 1):
        found = solve(edges, budget)
        if found is not None:
            return found
    raise ValueError(f"No conflict vertex cover of size at most {max_size}; raise --max-cover")


def orthant_cover(data: Data, cover: frozenset[int], max_cover: int = 20) -> list[tuple[int, ...]]:
    if len(cover) > max_cover:
        raise ValueError(f"Cover has {len(cover)} axes; raise --max-cover explicitly")
    if any(a not in cover and b not in cover for a, b in data.conflicts):
        raise ValueError("Not a vertex cover")
    outside = set(range(len(data.axes))) - cover
    ordered = sorted(cover)
    candidates: set[frozenset[int]] = set()
    for bits in range(1 << len(ordered)):
        chosen = {a for i, a in enumerate(ordered) if bits & (1 << i)}
        if any(a in chosen and b in chosen for a, b in data.conflicts):
            continue
        blocked = {b if a in chosen else a for a, b in data.conflicts
                   if a in chosen or b in chosen}
        candidates.add(frozenset(chosen | (outside - blocked)))
    # A closed orthant contains all its coordinate faces. Remove redundant ones.
    return sorted(tuple(sorted(s)) for s in candidates
                  if not any(s < t for t in candidates))


def pairs(data: Data, support: tuple[int, ...], tree: dict[int, Fraction]) -> list[tuple[int, int]]:
    source_only, target_only = set(support) - tree.keys(), tree.keys() - set(support)
    return [(i, j) for i in sorted(source_only) for j in sorted(target_only)
            if (min(i, j), max(i, j)) in data.conflicts]


def fixed_orthant(data: Data, support: tuple[int, ...], fixed: dict[int, Fraction] | None = None) -> dict:
    """Numerical SOCP. Optional fixed coordinates are used by the checker."""
    try:
        import cvxpy as cp
        import numpy as np
    except ImportError as exc:
        raise RuntimeError("Install checks/requirements.txt to run the solver") from exc
    if not support:
        value = sum(w * sum(b * b for b in tree.values())
                    for w, tree in zip(data.weights, data.trees))
        return {"support": support, "x": {}, "aux": [{} for _ in data.trees],
                "value": float(value), "status": "exact_empty_orthant", "residual": 0.0}
    position = {a: i for i, a in enumerate(support)}
    x = cp.Variable(len(support), nonneg=True)
    constraints, terms, auxiliaries = [], [], []
    if fixed is not None:
        constraints.append(x == [float(fixed.get(a, 0)) for a in support])
    for weight, tree in zip(data.weights, data.trees):
        baseline = cp.sum_squares(x - np.array([float(tree.get(a, 0)) for a in support]))
        baseline += sum(float(b * b) for a, b in tree.items() if a not in position)
        arcs = pairs(data, support, tree)
        rows, cols = sorted({i for i, _ in arcs}), sorted({j for _, j in arcs})
        v = {i: cp.Variable(nonneg=True) for i in rows}
        w = {j: cp.Variable(nonneg=True) for j in cols}
        for i, j in arcs:
            constraints.append(cp.SOC(v[i] + w[j], cp.hstack([
                2 * float(tree[j]) * x[position[i]], v[i] - w[j]])))
        terms.append(float(weight) * (baseline + sum(v.values()) + sum(w.values())))
        auxiliaries.append((v, w))
    problem = cp.Problem(cp.Minimize(sum(terms)), constraints)
    if not problem.is_dcp():
        raise AssertionError("The advertised conic model is not DCP")
    problem.solve(solver="CLARABEL", tol_gap_abs=1e-10, tol_gap_rel=1e-10,
                  tol_feas=1e-10, max_iter=500)
    if problem.status not in (cp.OPTIMAL, cp.OPTIMAL_INACCURATE) or x.value is None:
        raise RuntimeError(f"Solver did not return a usable point: {problem.status}")
    values = {a: max(0.0, float(x.value[position[a]])) for a in support}
    aux = [{"v": {i: max(0.0, float(q.value)) for i, q in v.items()},
            "w": {j: max(0.0, float(q.value)) for j, q in w.items()}}
           for v, w in auxiliaries]
    residual = 0.0
    for tree, av in zip(data.trees, aux):
        for i, j in pairs(data, support, tree):
            v, w = av["v"][i], av["w"][j]
            residual = max(residual, math.hypot(2 * float(tree[j]) * values[i], v - w) - v - w)
    if not math.isfinite(float(problem.value)) or not all(math.isfinite(z) for z in values.values()):
        raise RuntimeError("Nonfinite numerical solution")
    return {"support": support, "x": values, "aux": aux, "value": float(problem.value),
            "status": problem.status, "residual": residual}


def make_certificate(data: Data, solution: dict, digits: int = 12) -> dict:
    def rounded(v: float) -> Fraction:
        return Fraction(f"{max(0.0, v):.{digits}f}")
    support = solution["support"]
    x = {i: rounded(solution["x"][i]) for i in support}
    sample_bounds, total = [], Fraction(0)
    for weight, tree, raw in zip(data.weights, data.trees, solution["aux"]):
        arcs = pairs(data, support, tree)
        rows, cols = {i for i, _ in arcs}, {j for _, j in arcs}
        v = {i: rounded(raw["v"][i]) for i in rows}
        w = {j: rounded(raw["w"][j]) for j in cols}
        for i, j in arcs:
            if x[i] and not w[j]:
                w[j] = Fraction(1, 10 ** digits)
        for i, j in arcs:
            if w[j]:
                v[i] = max(v[i], x[i] ** 2 * tree[j] ** 2 / w[j])
        baseline = sum((x.get(i, 0) - tree.get(i, 0)) ** 2 for i in set(support) | tree.keys())
        upper = baseline + sum(v.values()) + sum(w.values())
        total += weight * upper
        sample_bounds.append({"v": {str(i): str(v[i]) for i in sorted(v)},
                              "w": {str(j): str(w[j]) for j in sorted(w)},
                              "squared_upper": str(upper)})
    return {"orthant": list(support), "lengths": {str(i): str(x[i]) for i in support},
            "sample_bounds": sample_bounds, "weighted_squared_upper": str(total)}


def verify_upper_certificate(data: Data, certificate: dict) -> Fraction:
    support = certificate.get("orthant")
    if (not isinstance(support, list) or not all(type(i) is int for i in support)
            or len(set(support)) != len(support)
            or not set(support) <= set(range(len(data.axes)))):
        raise ValueError("Invalid certificate orthant")
    if any(a in support and b in support for a, b in data.conflicts):
        raise ValueError("Certificate orthant contains incompatible axes")
    raw_x = certificate.get("lengths")
    if not isinstance(raw_x, dict) or set(raw_x) != {str(i) for i in support}:
        raise ValueError("Certificate lengths do not match the orthant")
    x = {i: rational(raw_x[str(i)]) for i in support}
    if any(q < 0 for q in x.values()):
        raise ValueError("Negative length")
    bounds = certificate.get("sample_bounds")
    if not isinstance(bounds, list) or len(bounds) != len(data.trees):
        raise ValueError("Wrong number of sample bounds")
    total = Fraction(0)
    for weight, tree, bound in zip(data.weights, data.trees, bounds):
        arcs = pairs(data, tuple(support), tree)
        rows, cols = {i for i, _ in arcs}, {j for _, j in arcs}
        if (not isinstance(bound, dict) or not isinstance(bound.get("v"), dict)
                or not isinstance(bound.get("w"), dict)
                or set(bound["v"]) != {str(i) for i in rows}
                or set(bound["w"]) != {str(j) for j in cols}):
            raise ValueError("Certificate auxiliary indices do not match incompatibilities")
        v = {i: rational(bound["v"][str(i)]) for i in rows}
        w = {j: rational(bound["w"][str(j)]) for j in cols}
        if any(q < 0 for q in [*v.values(), *w.values()]):
            raise ValueError("Negative conic auxiliary")
        if any(v[i] * w[j] < x[i] ** 2 * tree[j] ** 2 for i, j in arcs):
            raise ValueError("Infeasible rational cone constraint")
        baseline = sum((x.get(i, 0) - tree.get(i, 0)) ** 2 for i in set(support) | tree.keys())
        upper = baseline + sum(v.values()) + sum(w.values())
        if rational(bound.get("squared_upper")) != upper:
            raise ValueError("Incorrect squared upper value")
        total += weight * upper
    if rational(certificate.get("weighted_squared_upper")) != total:
        raise ValueError("Incorrect weighted upper value")
    return total


def compute(problem: dict, max_cover: int = 20) -> dict:
    data = prepare(problem)
    cover = data.supplied_cover
    if cover is None:
        # A small explicit cover is recommended for large inputs. The branch
        # search itself is exponential and is intentionally not advertised as
        # a polynomial-time preprocessing algorithm.
        cover = minimum_cover(data.conflicts, max_cover)
    orthants = orthant_cover(data, cover, max_cover)
    solutions = [fixed_orthant(data, support) for support in orthants]
    best = min(solutions, key=lambda s: s["value"])
    certificate = make_certificate(data, best)
    upper = verify_upper_certificate(data, certificate)
    return {"status": "numerical_optimization_with_exact_rational_upper_certificate",
            "scope": "The certificate proves feasibility and an objective upper bound, not global optimality.",
            "axes": [{"index": i, "side": data.side(i)} for i in range(len(data.axes))],
            "cover": sorted(cover), "cover_size": len(cover),
            "orthants_solved": len(orthants),
            "numerical_objective_estimate": best["value"],
            "largest_numerical_cone_residual": max(s["residual"] for s in solutions),
            "solver_statuses": [s["status"] for s in solutions],
            "rational_upper_as_float": float(upper), "certificate": certificate}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    parser.add_argument("--check", type=Path, help="Replay a result's rational upper certificate")
    parser.add_argument("--max-cover", type=int, default=20)
    args = parser.parse_args()
    problem = json.loads(args.input.read_text())
    if args.check:
        result = json.loads(args.check.read_text())
        value = verify_upper_certificate(prepare(problem), result["certificate"])
        output = {"valid_upper_certificate": True, "weighted_squared_upper": str(value),
                  "global_optimality_certified": False}
    else:
        output = compute(problem, args.max_cover)
    print(json.dumps(output, indent=2))


if __name__ == "__main__":
    main()
