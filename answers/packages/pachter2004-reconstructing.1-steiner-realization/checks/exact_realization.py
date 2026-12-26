#!/usr/bin/env python3
"""Exact active-basis realization enumerator; intended for tiny instances.

No numerical tolerances, floating LP solver, or hidden solver size cutoff.
Without --max-vertices the proved finite bound is used; this is terminating
but astronomically expensive. A smaller cap is reported as a bounded search.
An attained max(D) lower bound certifies a global optimum despite a small cap.
"""
from fractions import Fraction
from itertools import combinations
import argparse
import json

from steiner import connects, subsets, steiner_dp


def finite_bound(n, demands):
    s = n + sum(len(a) - 2 for a in demands)
    return s + s ** 4


def solve_square(rows, rhs):
    """Return the unique rational solution, or None for a singular basis."""
    m = len(rhs)
    a = [[Fraction(x) for x in row] + [Fraction(b)] for row, b in zip(rows, rhs)]
    for j in range(m):
        pivot = next((i for i in range(j, m) if a[i][j]), None)
        if pivot is None:
            return None
        a[j], a[pivot] = a[pivot], a[j]
        scale = a[j][j]
        a[j] = [x / scale for x in a[j]]
        for i in range(m):
            if i != j and a[i][j]:
                scale = a[i][j]
                a[i] = [x - scale * y for x, y in zip(a[i], a[j])]
    return tuple(a[i][-1] for i in range(m))


def connector_constraints(edges, data):
    """Rows a*x >= b, including nonnegativity and every connector lower bound."""
    m = len(edges)
    inequalities = {(tuple(int(i == j) for i in range(m)), Fraction()) for j in range(m)}
    for demand, value in data.items():
        found = False
        for mask in range(1 << m):
            row = tuple((mask >> i) & 1 for i in range(m))
            if connects([e for e, keep in zip(edges, row) if keep], demand):
                inequalities.add((row, value))
                found = True
        if not found:
            return None
    return sorted(inequalities)


def solve_topology(vertex_count, edges, data):
    """Exact least length on this topology, allowing zero edge lengths."""
    rows = connector_constraints(edges, data)
    if rows is None:
        return None
    m = len(edges)
    best = None
    seen = set()
    for basis in combinations(rows, m):
        weights = solve_square([a for a, _ in basis], [b for _, b in basis])
        if weights is None or weights in seen:
            continue
        seen.add(weights)
        if any(sum(a * x for a, x in zip(row, weights)) < b for row, b in rows):
            continue
        length = sum(weights, Fraction())
        if best is not None and length >= best[0]:
            continue
        graph = dict(zip(edges, weights))
        if any(steiner_dp(graph, demand) != value for demand, value in data.items()):
            continue
        best = length, graph
    return best


def realize(n, data, max_vertices=None):
    bound = finite_bound(n, data)
    cap = bound if max_vertices is None else min(max_vertices, bound)
    if cap < n:
        raise ValueError("the vertex limit must include all terminals")
    lower_bound = max(data.values(), default=Fraction())
    best = None
    searched = 0
    for count in range(n, cap + 1):
        complete = list(combinations(range(count), 2))
        for mask in range(1 << len(complete)):
            edges = [e for i, e in enumerate(complete) if mask >> i & 1]
            if not connects(edges, range(count)):
                continue
            searched += 1
            candidate = solve_topology(count, edges, data)
            if candidate is not None and (best is None or candidate[0] < best[0]):
                best = candidate
                if candidate[0] == lower_bound:
                    return result(best, bound, cap, searched, "global: attained max-demand lower bound")
    status = "global: exhausted proved finite bound" if cap == bound else "bounded search only"
    return result(best, bound, cap, searched, status)


def result(best, bound, cap, searched, status):
    return {
        "status": status,
        "proved_vertex_bound": bound,
        "searched_vertex_limit": cap,
        "topologies_examined": searched,
        "length": None if best is None else str(best[0]),
        "edges": None if best is None else [[u, v, str(w)] for (u, v), w in sorted(best[1].items())],
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("instance", help="JSON with n, r and values keyed by comma-separated terminal indices")
    parser.add_argument("--max-vertices", type=int)
    args = parser.parse_args()
    raw = json.load(open(args.instance))
    n, r = int(raw["n"]), int(raw["r"])
    if n < 2 or r < 2:
        raise ValueError("this interface expects n,r >= 2")
    data = {frozenset(map(int, a.split(","))): Fraction(v) for a, v in raw["values"].items()}
    if set(data) != set(subsets(n, r)):
        raise ValueError("provide exactly all subsets of sizes 2 through min(n,r)")
    if any(v < 0 for v in data.values()):
        raise ValueError("negative Steiner values are not realizable")
    print(json.dumps(realize(n, data, args.max_vertices), indent=2))


if __name__ == "__main__":
    main()
