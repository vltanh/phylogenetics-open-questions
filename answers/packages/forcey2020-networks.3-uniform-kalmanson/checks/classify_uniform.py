#!/usr/bin/env python3
"""Exact certificate prototype for fixed-order, all-weight Kalmanson resistance.

The witness search enumerates simple paths. It is intentionally a small-instance
reference implementation, not the polynomial two-disjoint-paths algorithm cited
in the paper. No third-party packages are required.

Input JSON: {"n": 5, "edges": [[0,1],...], "terminals": [0,1,2,3]}.
Use `python checks/classify_uniform.py input.json`.
"""
from __future__ import annotations

from collections import deque
from fractions import Fraction
from itertools import combinations
import json
from pathlib import Path
import sys


def normalize(n, edges):
    result = tuple(sorted(tuple(sorted(e)) for e in edges))
    if len(set(result)) != len(result) or any(
        len(e) != 2 or e[0] == e[1] or min(e) < 0 or max(e) >= n for e in result
    ):
        raise ValueError("Edges must be distinct unordered pairs of vertices 0,...,n-1.")
    return result


def adjacency(n, edges):
    adj = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    return [sorted(row) for row in adj]


def path_avoiding(adj, a, b, forbidden=frozenset()):
    if a in forbidden or b in forbidden:
        return None
    parent = {a: None}
    queue = deque([a])
    while queue:
        u = queue.popleft()
        if u == b:
            path = []
            while u is not None:
                path.append(u)
                u = parent[u]
            return tuple(reversed(path))
        for v in adj[u]:
            if v not in parent and v not in forbidden:
                parent[v] = u
                queue.append(v)
    return None


def crossing_linkage(adj, a, b, c, d):
    """Return vertex-disjoint a--c and b--d paths, or None."""
    if len({a, b, c, d}) != 4:
        raise ValueError("Four distinct terminal vertices are required.")

    def dfs(u, path, seen):
        if u == c:
            q = path_avoiding(adj, b, d, seen)
            return (tuple(path), q) if q else None
        for v in adj[u]:
            if v in seen or v in (b, d):
                continue
            found = dfs(v, path + [v], seen | {v})
            if found:
                return found
        return None

    return dfs(a, [a], {a})


def extend_linkage(n, edges, linkage):
    """Grow two rooted path trees until their disjoint union spans V."""
    p, q = linkage
    color = {v: 0 for v in p}
    color.update({v: 1 for v in q})
    forest = {tuple(sorted(e)) for path in (p, q) for e in zip(path, path[1:])}
    while len(color) < n:
        for u, v in edges:
            if (u in color) != (v in color):
                source, target = (u, v) if u in color else (v, u)
                color[target] = color[source]
                forest.add((u, v))
                break
        else:
            raise ValueError("The graph must be connected.")
    return frozenset(forest)


def inverse(matrix):
    n = len(matrix)
    a = [[Fraction(x) for x in row] + [Fraction(i == j) for j in range(n)]
         for i, row in enumerate(matrix)]
    for k in range(n):
        pivot = next((i for i in range(k, n) if a[i][k]), None)
        if pivot is None:
            raise ValueError("The graph must be connected.")
        a[k], a[pivot] = a[pivot], a[k]
        factor = a[k][k]
        a[k] = [x / factor for x in a[k]]
        for i in range(n):
            if i != k and a[i][k]:
                factor = a[i][k]
                a[i] = [x - factor * y for x, y in zip(a[i], a[k])]
    return [row[n:] for row in a]


def resistance_matrix(n, edges, conductances):
    """Independent voltage calculation by exact grounded-Laplacian inversion."""
    lap = [[Fraction(0) for _ in range(n)] for _ in range(n)]
    for (u, v), w in zip(edges, conductances):
        w = Fraction(w)
        if w <= 0:
            raise ValueError("Conductances must be positive.")
        lap[u][u] += w
        lap[v][v] += w
        lap[u][v] -= w
        lap[v][u] -= w
    grounded = inverse([row[:-1] for row in lap[:-1]])

    def entry(i, j):
        return grounded[i][j] if i < n - 1 and j < n - 1 else Fraction(0)

    return [[entry(i, i) + entry(j, j) - 2 * entry(i, j)
             for j in range(n)] for i in range(n)]


def pairing_sums(resistance, quartet):
    a, b, c, d = quartet
    return (resistance[a][b] + resistance[c][d],
            resistance[a][c] + resistance[b][d],
            resistance[a][d] + resistance[b][c])


def classify(n, edges, terminals):
    edges = normalize(n, edges)
    adj = adjacency(n, edges)
    if n < 1 or any(path_avoiding(adj, 0, v) is None for v in range(n)):
        raise ValueError("The graph must be nonempty and connected.")
    if len(set(terminals)) != len(terminals) or any(v < 0 or v >= n for v in terminals):
        raise ValueError("Terminals must be distinct vertices in their circular order.")
    tested = 0
    for quartet in combinations(terminals, 4):
        tested += 1
        linkage = crossing_linkage(adj, *quartet)
        if linkage:
            forest = extend_linkage(n, edges, linkage)
            epsilon = Fraction(1, 2 ** len(edges) + 1)
            conductances = [Fraction(1) if edge in forest else epsilon for edge in edges]
            resistance = resistance_matrix(n, edges, conductances)
            sums = pairing_sums(resistance, quartet)
            assert sums[1] < min(sums[0], sums[2])
            return {
                "uniform_kalmanson": False,
                "quartets_tested": tested,
                "crossing_quartet": quartet,
                "disjoint_paths": linkage,
                "spanning_two_forest": sorted(forest),
                "epsilon": [epsilon.numerator, epsilon.denominator],
                "conductances": [
                    {"edge": edge, "value": [w.numerator, w.denominator]}
                    for edge, w in zip(edges, conductances)
                ],
                "pairing_sums_ab_cd_ac_bd_ad_bc": [str(x) for x in sums],
                "both_kalmanson_inequalities_strictly_fail": True,
            }
    return {"uniform_kalmanson": True, "quartets_tested": tested,
            "criterion": "No vertex-disjoint paths connect alternating terminals."}


if __name__ == "__main__":
    data = json.loads(Path(sys.argv[1]).read_text())
    print(json.dumps(classify(data["n"], data["edges"], data["terminals"]), indent=2))
