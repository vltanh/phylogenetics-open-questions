#!/usr/bin/env python3
"""Exact open-book generator and LP construction.

Coordinates are [spine coordinates..., nonnegative page height].  The input
JSON has ``pages`` and ``points``; each point has ``page`` and ``coordinates``.
Integers and rational strings are accepted.  ``query`` is optional.

The reference membership solver enumerates independent column subsets.  It is
deliberately small and exact, not a polynomial-time LP implementation.  The
exported A, b, w>=0 system can be given to any rational LP solver.
"""
from __future__ import annotations

import argparse
from fractions import Fraction as F
from itertools import combinations
import json
from pathlib import Path


def vector(xs):
    return tuple(F(x) for x in xs)


def crossing(p, q):
    den = p[-1] + q[-1]
    if den <= 0:
        raise ValueError("a crossing requires positive total height")
    return tuple((q[-1] * x + p[-1] * y) / den for x, y in zip(p[:-1], q[:-1])) + (F(0),)


def mixture(points, weights):
    if not points or len(points) != len(weights):
        raise ValueError("nonempty matched arrays required")
    if any(w < 0 for w in weights) or sum(weights) != 1:
        raise ValueError("weights must be nonnegative and sum to one")
    return tuple(sum(w * p[j] for p, w in zip(points, weights)) for j in range(len(points[0])))


def generators(data):
    k = data["pages"]
    if not isinstance(k, int) or k < 1:
        raise ValueError("pages must be a positive integer")
    pts = [(x["page"], vector(x["coordinates"])) for x in data["points"]]
    if any(not isinstance(i, int) or not 0 <= i < k or not p or p[-1] < 0 for i, p in pts):
        raise ValueError("invalid page, dimension or height")
    if len({len(p) for _, p in pts}) > 1:
        raise ValueError("all coordinates must have equal dimension")
    spine = {p for _, p in pts if p[-1] == 0}
    cross = {crossing(p, q) for (i, p), (j, q) in combinations(pts, 2)
             if i != j and p[-1] > 0 and q[-1] > 0}
    seeds = tuple(sorted(spine | cross))
    pages = [tuple(sorted({p for j, p in pts if i == j or p[-1] == 0} | cross))
             for i in range(k)]
    return seeds, pages


def membership_lp(gens, query):
    q = vector(query)
    if gens and len(q) != len(gens[0]):
        raise ValueError("query dimension differs from generator dimension")
    A = [tuple(F(1) for _ in gens)]
    A.extend(tuple(p[j] for p in gens) for j in range(len(q)))
    return tuple(A), (F(1),) + q


def unique_solution(A, b):
    """Solve a consistent full-column-rank rational system, otherwise return None."""
    n = len(A[0]) if A else 0
    aug = [list(row) + [rhs] for row, rhs in zip(A, b)]
    pivots = []
    r = 0
    for c in range(n):
        pivot = next((z for z in range(r, len(aug)) if aug[z][c]), None)
        if pivot is None:
            return None
        aug[r], aug[pivot] = aug[pivot], aug[r]
        scale = aug[r][c]
        aug[r] = [x / scale for x in aug[r]]
        for z in range(len(aug)):
            if z != r:
                scale = aug[z][c]
                aug[z] = [x - scale * y for x, y in zip(aug[z], aug[r])]
        pivots.append(c)
        r += 1
    if any(all(x == 0 for x in row[:-1]) and row[-1] != 0 for row in aug):
        return None
    result = [F(0)] * n
    for z, c in enumerate(pivots):
        result[c] = aug[z][-1]
    return tuple(result)


def verify_feasible(A, b, weights):
    return len(weights) == (len(A[0]) if A else 0) and all(w >= 0 for w in weights) and all(
        sum(a * w for a, w in zip(row, weights)) == rhs for row, rhs in zip(A, b))


def verify_farkas(A, b, y):
    """A^T y >= 0 and b^T y < 0 certify absence of nonnegative Aw=b."""
    return len(y) == len(b) and sum(u * v for u, v in zip(b, y)) < 0 and all(
        sum(A[r][c] * y[r] for r in range(len(b))) >= 0 for c in range(len(A[0])))


def reference_membership(gens, query):
    A, b = membership_lp(gens, query)
    n = len(gens)
    for size in range(1, min(n, len(b)) + 1):
        for idx in combinations(range(n), size):
            sub = tuple(tuple(row[c] for c in idx) for row in A)
            sol = unique_solution(sub, b)
            if sol is None or any(w < 0 for w in sol):
                continue
            weights = [F(0)] * n
            for c, w in zip(idx, sol):
                weights[c] = w
            assert verify_feasible(A, b, weights)
            return tuple(weights)
    return None


def crossing_mixture_certificate(left, lw, right, rw, seeds):
    """Explicit exact spine certificate for the crossing of two page mixtures."""
    p, q = mixture(left, lw), mixture(right, rw)
    total = p[-1] + q[-1]
    if total <= 0:
        raise ValueError("at least one mixture must have positive height")
    weights = {z: F(0) for z in seeds}
    for u, a in zip(left, lw):
        for v, b in zip(right, rw):
            if u[-1] + v[-1] == 0:
                continue
            z = crossing(u, v)
            if z not in weights:
                raise ValueError("generators are not from distinct pages of this sample")
            weights[z] += a * b * (u[-1] + v[-1]) / total
    assert all(w >= 0 for w in weights.values()) and sum(weights.values()) == 1
    assert mixture(tuple(weights), tuple(weights.values())) == crossing(p, q)
    return weights


def jsonable(x):
    if isinstance(x, F):
        return str(x)
    if isinstance(x, (tuple, list)):
        return [jsonable(z) for z in x]
    if isinstance(x, dict):
        return {k: jsonable(v) for k, v in x.items()}
    return x


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    args = parser.parse_args()
    data = json.loads(args.input.read_text())
    seeds, pages = generators(data)
    m = len(data["points"])
    d = len(data["points"][0]["coordinates"]) - 1 if m else data.get("spine_dimension", 0)
    out = {"spine_seeds": seeds, "page_generators": pages,
           "finite_iteration_bound": min(d + 3, 1 + m + m * m),
           "solver": "exact basis enumeration; not polynomial in dimension"}
    if "query" in data:
        q = data["query"]
        gens = pages[q["page"]]
        A, b = membership_lp(gens, q["coordinates"])
        cert = reference_membership(gens, q["coordinates"])
        out["membership_lp"] = {"A": A, "b": b, "weights_nonnegative": True}
        out["query"] = {"member": cert is not None, "exact_weights": cert}
    print(json.dumps(jsonable(out), indent=2))


if __name__ == "__main__":
    main()
