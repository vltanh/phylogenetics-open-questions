#!/usr/bin/env python3
"""Exact quadratic certificate for a fixed ordered one-lineage sunlet.

No numerical optimizer, topology search, or statistical acceptance threshold.
The cycle order is [hybrid, path leaf 0, ..., path leaf n+2].
Input CF values must be integers or rational strings, never floating point.
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import combinations
import json
from pathlib import Path


@dataclass
class Table:
    labels: tuple[str, ...]
    rows: dict[tuple[int, int, int, int], tuple[F, F, F]]

    @property
    def n(self):
        return len(self.labels) - 4

    def H(self, i, j, k):
        return self.rows[(0, i + 1, j + 1, k + 1)]

    def T(self, i, j, k, l):
        return self.rows[(i + 1, j + 1, k + 1, l + 1)]


def rational(x):
    if isinstance(x, bool) or not isinstance(x, (int, str)):
        raise ValueError("CF values must be integers or rational strings")
    return F(x)


def load_table(obj):
    labels = tuple(obj["cycle_order"])
    if len(labels) < 5 or any(not isinstance(x, str) for x in labels) or len(set(labels)) != len(labels):
        raise ValueError("cycle_order must contain at least five distinct string labels")
    idx = {x: i for i, x in enumerate(labels)}
    rows = {}
    for row in obj["quartets"]:
        q = tuple(idx[x] for x in row["taxa"])
        if len(q) != 4 or tuple(sorted(set(q))) != q:
            raise ValueError("quartet taxa must follow cycle_order and be distinct")
        if q in rows or len(row["cf"]) != 3:
            raise ValueError("duplicate quartet or CF triple with wrong length")
        rows[q] = tuple(rational(x) for x in row["cf"])
    if set(rows) != set(combinations(range(len(labels)), 4)):
        raise ValueError("exactly one row is required for every four-taxon subset")
    return Table(labels, rows)


def dump_table(T):
    return {"cycle_order": list(T.labels), "quartets": [
        {"taxa": [T.labels[i] for i in q], "cf": [str(x) for x in v]}
        for q, v in sorted(T.rows.items())]}


def forward(g, z):
    """Published NMSC map, conditional on the single hybrid lineage's parent."""
    g, z = F(g), list(map(F, z))
    m = len(z) + 1
    prod = {}
    for i in range(m):
        prod[i, i] = F(1)
        for j in range(i + 1, m):
            prod[i, j] = prod[i, j - 1] * z[j - 1]
    rows = {}
    for i, j, k in combinations(range(m), 3):
        u, v = prod[i, j], prod[j, k]
        rows[0, i + 1, j + 1, k + 1] = (
            g * (1 - 2 * u / 3) + (1 - g) * v / 3,
            g * u / 3 + (1 - g) * v / 3,
            g * u / 3 + (1 - g) * (1 - 2 * v / 3))
    for i, j, k, l in combinations(range(m), 4):
        u = prod[j, k]
        rows[i + 1, j + 1, k + 1, l + 1] = (1 - 2 * u / 3, u / 3, u / 3)
    return Table(tuple(["h"] + [f"x{i}" for i in range(m)]), rows)


def extracted(T):
    n, last = T.n, T.n + 2
    L = {(i, j): T.H(i, j, last)[0] - T.H(i, j, last)[1]
         for i, j in combinations(range(last), 2)}
    R = {(i, j): T.H(0, i, j)[2] - T.H(0, i, j)[1]
         for i, j in combinations(range(1, last + 1), 2)}
    ell = {i: L[i, i + 1] for i in range(n + 1)}
    rho = {i: R[i, i + 1] for i in range(1, n + 2)}
    gap = {i: ell[i] + rho[i] for i in range(1, n + 1)}
    return L, R, ell, rho, gap


def residuals(T):
    """Yield all explicit linear/quadratic equations, with diagnostic names."""
    n, last = T.n, T.n + 2
    L, R, ell, rho, gap = extracted(T)
    for i, j, k in combinations(range(last + 1), 3):
        a, b, c = T.H(i, j, k)
        yield ("hybrid_sum", i, j, k), a + b + c - 1
        yield ("hybrid_left", i, j, k), a - b - L[i, j]
        yield ("hybrid_right", i, j, k), c - b - R[j, k]
    for i, j, k, l in combinations(range(last + 1), 4):
        a, b, c = T.T(i, j, k, l)
        yield ("tree_sum", i, j, k, l), a + b + c - 1
        yield ("tree_equal", i, j, k, l), b - c
        yield ("tree_gap", i, j, k, l), 3 * b + L[j, k] + R[j, k] - 1
    for j in range(1, n + 1):
        for i in range(j):
            yield ("left_step", i, j), L[i, j + 1] - L[i, j] - ell[j] + L[i, j] * gap[j]
    for i in range(1, n + 1):
        for j in range(i + 2, last + 1):
            yield ("right_step", i, j), R[i, j] - R[i + 1, j] - rho[i] + R[i + 1, j] * gap[i]
    for i, j in combinations(range(1, n + 1), 2):
        yield ("ratio", i, j), ell[i] * rho[j] - ell[j] * rho[i]


def check(T):
    n = T.n
    L, R, ell, rho, gap = extracted(T)
    bad = [(name, str(x)) for name, x in residuals(T) if x]
    if bad:
        return {"accepted": False, "reason": "polynomial equations", "failures": bad}
    a, b = ell[0], rho[n + 1]
    if a < 0 or b < 0 or any(ell[i] < 0 or rho[i] < 0 or gap[i] >= 1 for i in gap):
        return {"accepted": False, "reason": "nonnegative contrasts or finite-length bound"}
    active = [i for i in gap if gap[i] > 0]
    if active:
        p = active[0]
        if ell[p] <= 0 or rho[p] <= 0 or gap[p] * a >= ell[p] or gap[p] * b >= rho[p]:
            return {"accepted": False, "reason": "inheritance or endpoint feasibility", "pivot": p}
        g = ell[p] / gap[p]
        branch = {"case": "identified", "pivot": p, "gamma": str(g)}
    else:
        if a + b >= 1:
            return {"accepted": False, "reason": "empty collapsed parameter fiber"}
        g = (a + 1 - b) / 2
        branch = {"case": "collapsed", "gamma_open_interval": [str(a), str(1 - b)],
                  "gamma": str(g), "gamma_choice": "midpoint witness"}
    z = [1 - a / g] + [1 - gap[i] for i in range(1, n + 1)] + [1 - b / (1 - g)]
    return {"accepted": True, **branch, "edge_survival": [str(x) for x in z],
            "observable_edges": [[T.labels[i + 1], T.labels[i + 2]] for i in range(n + 2)],
            "scope": "fixed cycle order; one lineage per cycle vertex; finite nonnegative path lengths"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    args = parser.parse_args()
    try:
        T = load_table(json.loads(args.input.read_text()))
        result = check(T)
    except (KeyError, ValueError, TypeError, ZeroDivisionError) as exc:
        parser.error(str(exc))
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
