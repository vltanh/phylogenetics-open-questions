#!/usr/bin/env python3
"""Exact minimum-spread solver and literal shallow-network realization.

Standard-library exact search is the default. Optional SciPy MILP returns an
exactly checked feasible order, but its numerical optimality claim is not used
as a rigorous certificate. --method hybrid uses that order as an upper bound
and then completes the exact search for smaller thresholds.
"""
from __future__ import annotations

import argparse
import json
from functools import lru_cache


def validate(n: int, rows) -> tuple[frozenset[int], ...]:
    if not isinstance(n, int) or isinstance(n, bool) or n < 2:
        raise ValueError("at least two taxa are required")
    result = []
    for row in rows:
        if any(not isinstance(x, int) or isinstance(x, bool) or not 0 <= x < n for x in row):
            raise ValueError("row entries must be taxon integers in range(n)")
        result.append(frozenset(row))
    return tuple(result)


def run_count(row, order) -> int:
    previous = False
    result = 0
    for x in order:
        current = x in row
        result += current and not previous
        previous = current
    return result


def score(rows, order) -> int:
    # Every network contains the full cluster and singleton clusters.
    return max([1] + [run_count(row, order) for row in rows])


def normalized(n: int, rows) -> tuple[frozenset[int], ...]:
    # Duplicates are harmless. Preserve the first occurrence for reproducibility.
    answer = []
    seen = set()
    for row in tuple(rows) + (frozenset(range(n)),):
        if len(row) >= 2 and row not in seen:
            seen.add(row)
            answer.append(row)
    return tuple(answer)


def realization(n: int, rows):
    """A simple temporal stack-free rooted network of height exactly three."""
    rows = normalized(n, validate(n, rows))
    vertices = ["root"]
    edges = []
    for i, row in enumerate(rows):
        for b in (0, 1):
            v = f"r:{i}:{b}"
            vertices.append(v)
            edges.append(("root", v))
            edges.extend((v, f"h:{x}") for x in sorted(row))
    for x in range(n):
        vertices.extend((f"h:{x}", f"l:{x}"))
        edges.append((f"h:{x}", f"l:{x}"))
    times = {v: (0 if v == "root" else 2 if v.startswith("l:") else 1) for v in vertices}
    return {"vertices": vertices, "edges": edges, "times": times,
            "leaf_labels": {f"l:{x}": x for x in range(n)}}


def descendants(graph):
    """Independent literal reachability; does not use the input matrix rows."""
    succ = {v: [] for v in graph["vertices"]}
    for u, v in graph["edges"]:
        succ[u].append(v)
    out = {}
    for start in graph["vertices"]:
        reached = {start}
        stack = [start]
        while stack:
            v = stack.pop()
            for w in succ[v]:
                if w not in reached:
                    reached.add(w)
                    stack.append(w)
        out[start] = frozenset(graph["leaf_labels"][v] for v in reached if v in graph["leaf_labels"])
    return out


def threshold_order(n: int, rows, k: int):
    """Complete memoized prefix search; counters can only increase.

    Equal incidence columns may be chosen in increasing taxon order: exchanging
    two such labels in a full order leaves every membership word unchanged.
    This symmetry rule does not assume that equal columns must be adjacent.
    """
    rows = normalized(n, validate(n, rows))
    if k < 1:
        return None, {"states": 0}
    bits = tuple(tuple(int(x in row) for row in rows) for x in range(n))
    full = (1 << n) - 1

    @lru_cache(maxsize=None)
    def visit(mask, last, counts):
        if mask == full:
            return ()
        previous = (0,) * len(rows) if last == n else bits[last]
        seen_types = set()
        for x in range(n):
            if mask >> x & 1 or bits[x] in seen_types:
                continue
            seen_types.add(bits[x])
            updated = tuple(c + int(cur and not old)
                            for c, cur, old in zip(counts, bits[x], previous))
            if max(updated, default=0) > k:
                continue
            tail = visit(mask | (1 << x), x, updated)
            if tail is not None:
                return (x,) + tail
        return None

    order = visit(0, n, (0,) * len(rows))
    states = visit.cache_info().currsize
    return order, {"states": states}


def milp_candidate(n: int, rows):
    """Polynomial-size position/run-start integer program, optional SciPy."""
    import numpy as np
    from scipy.optimize import Bounds, LinearConstraint, milp
    from scipy.sparse import coo_matrix

    rows = normalized(n, validate(n, rows))
    m = len(rows)
    # P[x,t], Y[i,t], K. Y identifies a 0-to-1 transition exactly.
    psize = n * n
    ysize = m * n
    kvar = psize + ysize
    size = kvar + 1
    objective = np.zeros(size)
    objective[kvar] = 1
    lower = np.zeros(size)
    upper = np.ones(size)
    lower[kvar] = 1
    upper[kvar] = (n + 1) // 2
    ri, ci, val, lo, hi = [], [], [], [], []

    def constraint(coeff, lb=-np.inf, ub=np.inf):
        i = len(lo)
        for j, a in coeff.items():
            if a:
                ri.append(i); ci.append(j); val.append(a)
        lo.append(lb); hi.append(ub)

    for x in range(n):
        constraint({x*n+t: 1 for t in range(n)}, 1, 1)
    for t in range(n):
        constraint({x*n+t: 1 for x in range(n)}, 1, 1)
    for i, row in enumerate(rows):
        for t in range(n):
            y = psize + i*n+t
            # Y <= current membership.
            c = {x*n+t: -1 for x in row}; c[y] = 1
            constraint(c, ub=0)
            # Y + previous membership <= 1.
            c = ({x*n+t-1: 1 for x in row} if t else {}); c[y] = 1
            constraint(c, ub=1)
            # current membership <= Y + previous membership.
            c = {x*n+t: 1 for x in row}
            if t:
                c.update({x*n+t-1: -1 for x in row})
            c[y] = -1
            constraint(c, ub=0)
        c = {psize+i*n+t: 1 for t in range(n)}; c[kvar] = -1
        constraint(c, ub=0)
    matrix = coo_matrix((val, (ri, ci)), shape=(len(lo), size)).tocsc()
    result = milp(objective, integrality=np.ones(size), bounds=Bounds(lower, upper),
                  constraints=LinearConstraint(matrix, np.array(lo), np.array(hi)),
                  options={"mip_rel_gap": 0.0})
    if result.x is None:
        raise RuntimeError(f"MILP did not return a candidate: {result.message}")
    order = tuple(int(np.argmax(result.x[t:psize:n])) for t in range(n))
    if sorted(order) != list(range(n)):
        raise RuntimeError("MILP returned a nonintegral/invalid permutation")
    return order, {"solver_status": int(result.status),
                   "variables": size, "constraints": len(lo),
                   "exactly_checked_upper_bound": score(rows, order),
                   "optimality": "numerical solver claim only; use exact/hybrid for certification"}


def solve(n: int, rows, method="exact"):
    rows = validate(n, rows)
    order = tuple(range(n))
    records = []
    if method in ("milp", "hybrid"):
        order, record = milp_candidate(n, rows)
        records.append(record)
    upper = score(rows, order)
    if method == "milp":
        return {"order": order, "spread": upper, "status": "feasible upper bound", "records": records}
    # Starting at 1, failure at every preceding integer certifies minimality.
    for k in range(1, upper):
        candidate, record = threshold_order(n, rows, k)
        records.append({"threshold": k, "feasible": candidate is not None, **record})
        if candidate is not None:
            return {"order": candidate, "spread": k, "status": "exact optimum", "records": records}
    return {"order": order, "spread": upper, "status": "exact optimum", "records": records}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", help="JSON object with n and rows")
    parser.add_argument("--method", choices=("exact", "milp", "hybrid"), default="exact")
    parser.add_argument("--network", action="store_true", help="emit the incidence network instead")
    args = parser.parse_args()
    with open(args.input, encoding="utf-8") as source:
        data = json.load(source)
    result = realization(data["n"], data["rows"]) if args.network else solve(data["n"], data["rows"], args.method)
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
