#!/usr/bin/env python3
"""Exact marked-leaf spanning trees; polynomial when marked degrees are <= 2.

Input JSON: {"n": N, "edges": [[u,v],...], "marked": [v,...],
             "weights": {"v": "nonnegative rational",...}}
Weights penalize marked internal vertices. Output includes the actual tree.
"""
from __future__ import annotations
from fractions import Fraction
from itertools import combinations
import json
import sys


class DSU:
    def __init__(self, vertices):
        self.p = {v: v for v in vertices}
        self.rank = {v: 0 for v in vertices}

    def find(self, v):
        if self.p[v] != v:
            self.p[v] = self.find(self.p[v])
        return self.p[v]

    def union(self, u, v):
        u, v = self.find(u), self.find(v)
        if u == v:
            return False
        if self.rank[u] < self.rank[v]:
            u, v = v, u
        self.p[v] = u
        if self.rank[u] == self.rank[v]:
            self.rank[u] += 1
        return True


def forest(vertices, edges):
    d = DSU(vertices)
    chosen = []
    for u, v in edges:
        if u in d.p and v in d.p and d.union(u, v):
            chosen.append((u, v))
    return d, chosen


def connected(vertices, edges):
    if not vertices:
        return False
    d, _ = forest(vertices, edges)
    return len({d.find(v) for v in vertices}) == 1


def solve(n, edges, marked, weights=None):
    vertices = set(range(n))
    marked = set(marked)
    edges = sorted({tuple(sorted(e)) for e in edges})
    if not marked <= vertices:
        raise ValueError("Marked vertex outside vertex set")
    if any(u == v or u not in vertices or v not in vertices for u, v in edges):
        raise ValueError("Edges must have distinct valid endpoints")
    if not connected(vertices, edges):
        raise ValueError("Connected graph required; apply componentwise to a forest")
    if marked == vertices:
        raise ValueError("At least one unmarked vertex is required")
    if any(u in marked and v in marked for u, v in edges):
        raise ValueError("Marked vertices must be independent")
    weight = {v: Fraction((weights or {}).get(str(v), (weights or {}).get(v, 1))) for v in marked}
    if any(w < 0 for w in weight.values()):
        raise ValueError("Weights must be nonnegative")
    adj = {v: [] for v in vertices}
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    core = vertices - marked
    d, core_tree = forest(core, edges)
    c = len({d.find(v) for v in core})
    if all(len(adj[v]) <= 2 for v in marked):
        quotient = DSU({d.find(v) for v in core})
        links = []
        for v in marked:
            if len(adj[v]) == 2:
                a, b = map(d.find, adj[v])
                if a != b:
                    links.append((weight[v], v, a, b))
        selected = set()
        for _, v, a, b in sorted(links):
            if quotient.union(a, b):
                selected.add(v)
        assert len(selected) == c - 1
        tree = list(core_tree)
        for v in sorted(marked):
            for u in (adj[v] if v in selected else adj[v][:1]):
                tree.append(tuple(sorted((u, v))))
        mode = "binary-quotient-mst"
    else:
        best = None
        # Exact connector enumeration, not a claimed polynomial-time algorithm.
        for size in range(len(marked) + 1):
            for subset in combinations(sorted(marked), size):
                chosen = set(subset)
                cost = sum((weight[v] for v in chosen), Fraction())
                key = (cost, size, subset)
                if (best is None or key < best[0]) and connected(core | chosen, edges):
                    best = (key, chosen)
        assert best is not None
        selected = best[1]
        _, tree = forest(core | selected, edges)
        for v in sorted(marked - selected):
            tree.append(tuple(sorted((v, adj[v][0]))))
        mode = "exact-connector-enumeration"
    tree = sorted(set(tree))
    degree = {v: 0 for v in vertices}
    for u, v in tree:
        degree[u] += 1
        degree[v] += 1
    internal = sorted(v for v in marked if degree[v] != 1)
    result = {
        "mode": mode, "tree": tree, "internal": internal,
        "leaves": sorted(marked - set(internal)),
        "internal_cost": str(sum((weight[v] for v in internal), Fraction())),
        "core_components": c,
    }
    assert len(tree) == n - 1 and connected(vertices, tree)
    assert set(tree) <= set(edges)
    assert set(internal) <= selected
    return result


if __name__ == "__main__":
    data = json.load(sys.stdin)
    print(json.dumps(solve(data["n"], data["edges"], data["marked"], data.get("weights")), indent=2))
