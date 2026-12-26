#!/usr/bin/env python3
"""Exact independent checks; no Lean compiler or floating-point certificate."""
from fractions import Fraction as Q
from itertools import combinations
import json
from pathlib import Path


def binary_graphs(n):
    trees = [frozenset((min(-1, i), max(-1, i)) for i in range(3))]
    for leaf in range(3, n):
        nxt = []
        for edges in trees:
            vertex = min(min(e) for e in edges) - 1
            for u, v in sorted(edges):
                es = set(edges)
                es.remove((u, v))
                es.update(tuple(sorted(e)) for e in [(u, vertex), (v, vertex), (leaf, vertex)])
                nxt.append(frozenset(es))
        trees = nxt
    return trees


def adjacency(edges):
    adj = {}
    for u, v in edges:
        adj.setdefault(u, set()).add(v)
        adj.setdefault(v, set()).add(u)
    return adj


def component(adj, start, forbidden):
    seen, todo = set(), [start]
    while todo:
        v = todo.pop()
        if v in seen:
            continue
        seen.add(v)
        todo.extend(w for w in adj[v] if (v, w) != forbidden and (w, v) != forbidden)
    return seen


def edge_clusters(edges):
    """Root/anchor is leaf 0; clusters are components away from the anchor."""
    adj = adjacency(edges)
    out = {}
    for edge in edges:
        side = component(adj, edge[0], edge)
        if 0 in side:
            side = set(adj) - side
        out[edge] = frozenset(v for v in side if v >= 0)
    assert len(set(out.values())) == len(out)
    return out


def graph_prune_groups(edges, retained):
    """Minimal spanning subtree then literal degree-two suppression.
    This does not use split intersections to construct the concatenation groups.
    """
    adj = adjacency(edges)
    # An edge survives exactly when it occurs on a path between retained leaves.
    kept = set()
    for a, b in combinations(sorted(retained), 2):
        stack = [(a, None, [])]
        while stack:
            v, parent, path = stack.pop()
            if v == b:
                kept.update(path)
                break
            stack.extend((w, v, path + [tuple(sorted((v, w)))]) for w in adj[v] if w != parent)
    sub = adjacency(kept)
    vertices = {v for v in sub if v in retained or len(sub[v]) != 2}
    groups, visited = [], set()
    for v in vertices:
        for w in sub[v]:
            edge = tuple(sorted((v, w)))
            if edge in visited:
                continue
            chain = [edge]
            prev, cur = v, w
            while cur not in vertices:
                nxt = next(z for z in sub[cur] if z != prev)
                chain.append(tuple(sorted((cur, nxt))))
                prev, cur = cur, nxt
            visited.update(chain)
            side = component(sub, v, chain[0])
            # If the starting side contains the anchor, use its complement.
            if 0 in side:
                side = set(sub) - side
            group_cluster = frozenset(side & retained)
            groups.append((group_cluster, frozenset(chain)))
    assert visited == kept
    return dict(groups)


def laminar(support):
    return all(a <= b or b <= a or not a & b for a in support for b in support)


def prune(weights, retained):
    out = {}
    for s, value in weights.items():
        t = s & retained
        if t:
            out[t] = out.get(t, Q(0)) + value
    return {s: v for s, v in out.items() if v}


def square_energy(weights):
    return sum(v * v for v in weights.values())


def verify():
    counts = {"binary_trees": 0, "graph_restrictions": 0, "fiber_groups": 0,
              "exact_energy_inequalities": 0, "sharp_families": 0,
              "relaxation_rows": 0, "unresolved_supports": 0}
    for n in range(3, 7):
        trees = binary_graphs(n)
        assert len(trees) == [1, 3, 15, 105][n - 3]
        for edges in trees:
            counts["binary_trees"] += 1
            clusters = edge_clusters(edges)
            assert laminar(clusters.values())
            for size in range(3, n + 1):
                for subset in combinations(range(1, n), size - 1):
                    retained = frozenset((0,) + subset)
                    lower = retained - {0}
                    fibers = {}
                    for edge, s in clusters.items():
                        if s & lower:
                            fibers.setdefault(s & lower, set()).add(edge)
                    literal = graph_prune_groups(edges, retained)
                    assert {t: frozenset(es) for t, es in fibers.items()} == literal
                    counts["graph_restrictions"] += 1
                    for t, es in fibers.items():
                        assert len(es) <= n - size + 1
                        ss = [clusters[e] for e in es]
                        assert all(a <= b or b <= a for a in ss for b in ss)
                        counts["fiber_groups"] += 1
                    # Signed rational differences: cancellations included.
                    for seed in (0, 1, 2):
                        v = {s: Q(((j + 1) * (seed + 3)) % 13 - 6, j % 3 + 1)
                             for j, s in enumerate(sorted(clusters.values(), key=lambda s: (len(s), sorted(s))))}
                        pv = prune(v, lower)
                        assert square_energy(pv) <= (n - size + 1) * square_energy(v)
                        counts["exact_energy_inequalities"] += 1
    # Every laminar support on four non-anchor taxa, including unresolved trees.
    taxa = frozenset(range(1, 5))
    allsplits = [frozenset(c) for k in range(1, 5) for c in combinations(taxa, k)]
    for bits in range(1 << len(allsplits)):
        ss = [s for j, s in enumerate(allsplits) if bits >> j & 1]
        if not laminar(ss):
            continue
        counts["unresolved_supports"] += 1
        weights = {s: Q(j % 5 + 1, 3) for j, s in enumerate(ss)}
        for kept in (frozenset((1, 2)), frozenset((1, 3, 4))):
            projected = prune(weights, kept)
            # Evaluate every possible lower split, including those absent from target.
            target = {frozenset((1,)): Q(2), kept: Q(1)}
            for k in range(1, len(kept) + 1):
                for c in combinations(sorted(kept), k):
                    t = frozenset(c)
                    row = sum(w for s, w in weights.items() if s & kept == t)
                    assert row == projected.get(t, Q(0))
                    eps = Q(1, 2)
                    residual = row - target.get(t, Q(0))
                    assert (abs(residual) <= eps) == (-eps <= residual <= eps)
                    counts["relaxation_rows"] += 1
    for m in range(65):
        U, L = frozenset(range(m + 2)), frozenset((0, m + 1))
        ladder = [frozenset(range(j + 1)) for j in range(m + 1)]
        assert laminar(ladder)
        assert all(s & L == frozenset((0,)) for s in ladder)
        assert len(U - L) == m
        weights = {s: Q(1) for s in ladder}
        assert square_energy(weights) == m + 1
        assert square_energy(prune(weights, L)) == (m + 1) ** 2
        counts["sharp_families"] += 1
    # Positive binary four-taxon counterexample; anchor is not in these clades.
    S = [frozenset(s) for s in [(0,), (1,), (2,), (0, 1), (0, 1, 2)]]
    F = {frozenset((0,)), frozenset((0, 1))}
    x = {s: Q(1) for s in S}
    y = {s: Q(7, 6) if s in F else Q(1) for s in S}
    L = frozenset((0, 2))
    assert laminar(S) and len(S) == 2 * 4 - 3
    assert all(v > 0 for v in x.values()) and all(v > 0 for v in y.values())
    difference = {s: y[s] - x[s] for s in S}
    energy = square_energy(difference)
    assert energy == Q(1, 18) < Q(1, 4) ** 2
    tx, ty = prune(x, L), prune(y, L)
    assert tx == {frozenset((0,)): Q(2), frozenset((2,)): Q(1), L: Q(1)}
    assert max(abs(ty.get(s, 0) - tx.get(s, 0)) for s in tx) == Q(1, 3) > Q(1, 4)
    assert 2 * Q(1, 4) < min(tx.values())
    # At 64 taxa the squared sharp factor 62 exceeds (log_2 64)^2 = 36.
    assert 62 > 6 ** 2
    counts["four_taxon_witness"] = {"source_distance_squared": str(energy),
        "radius": "1/4", "projected_residual": "1/3", "minimum_target_edge": "1"}
    counts["all_checks_passed"] = True
    return counts


if __name__ == "__main__":
    result = verify()
    print(json.dumps(result, indent=2, sort_keys=True))
