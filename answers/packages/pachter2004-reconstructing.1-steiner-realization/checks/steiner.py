#!/usr/bin/env python3
"""Exact finite graph semantics and the proposed Steiner sparsification.

All weights are Fraction. Exhaustive connector selection is deliberately slow
but has no size cap. It is independent of the shortest-path proof and makes
small proof witnesses directly reproducible.
"""
from fractions import Fraction
from itertools import combinations


def edge(u, v):
    if u == v:
        raise ValueError("loops are not needed")
    return tuple(sorted((u, v)))


def connects(edges, terminals):
    terminals = set(terminals)
    if len(terminals) <= 1:
        return True
    reach = {min(terminals)}
    changed = True
    while changed:
        changed = False
        for u, v in edges:
            if u in reach or v in reach:
                before = len(reach)
                reach.update((u, v))
                changed |= len(reach) != before
    return terminals <= reach


def lex_connector(graph, terminals):
    """Least connector for (ordinary length, distinct binary edge priorities)."""
    items = sorted(graph.items())
    best = None
    for mask in range(1 << len(items)):
        chosen = [e for i, (e, _) in enumerate(items) if mask >> i & 1]
        if not connects(chosen, terminals):
            continue
        cost = sum((w for i, (_, w) in enumerate(items) if mask >> i & 1), Fraction())
        key = (cost, mask)
        if best is None or key < best[0]:
            best = key, frozenset(chosen)
    if best is None:
        raise ValueError("unconnected demand")
    return best


def subsets(n, r):
    return [frozenset(s) for k in range(2, min(n, r) + 1)
            for s in combinations(range(n), k)]


def signature(graph, demands):
    return {tuple(sorted(s)): lex_connector(graph, s)[0][0] for s in demands}


def neighbors(edges):
    adj = {}
    for u, v in edges:
        adj.setdefault(u, set()).add(v)
        adj.setdefault(v, set()).add(u)
    return adj


def pieces(tree, demand):
    """Partition an actual pruned Steiner tree into its maximal marked paths."""
    adj = neighbors(tree)
    marked = set(demand) | {v for v in adj if len(adj[v]) >= 3}
    assert all(len(adj[v]) != 1 or v in demand for v in adj)
    used = set()
    paths = []
    for a in sorted(marked):
        for b in sorted(adj[a]):
            if edge(a, b) in used:
                continue
            path = [a, b]
            used.add(edge(a, b))
            prev, cur = a, b
            while cur not in marked:
                assert len(adj[cur]) == 2
                nxt = next(v for v in adj[cur] if v != prev)
                used.add(edge(cur, nxt))
                path.append(nxt)
                prev, cur = cur, nxt
            paths.append(path)
    assert used == set(tree)
    assert len(paths) <= 2 * len(demand) - 3
    return marked, paths


def sparsify(graph, terminals, demands):
    """Return a weighted topological minor and detailed local certificates."""
    terminals = set(terminals)
    if any(w <= 0 for w in graph.values()):
        raise ValueError("this routine expects positive input weights")
    selected = []
    all_pieces = []
    branch_markers = set()
    for demand in demands:
        _, tree = lex_connector(graph, demand)
        marked, paths = pieces(tree, demand)
        branch_markers.update(marked - set(demand))
        selected.append(tree)
        all_pieces += paths

    union = set().union(*selected) if selected else set()
    reduced = {e: graph[e] for e in union}
    certificate = {"pieces": all_pieces, "branch_markers": sorted(branch_markers),
                   "union": sorted(union), "suppressions": []}
    while True:
        adj = neighbors(reduced)
        eligible = [v for v in adj if v not in terminals and len(adj[v]) == 2]
        if not eligible:
            break
        v = min(eligible)
        u, z = sorted(adj[v])
        e1, e2, e3 = edge(u, v), edge(v, z), edge(u, z)
        new_weight = reduced.pop(e1) + reduced.pop(e2)
        old_weight = reduced.get(e3)
        reduced[e3] = new_weight if old_weight is None else min(new_weight, old_weight)
        certificate["suppressions"].append((v, u, z, str(new_weight)))
    return reduced, certificate


def check_path_certificate(graph, terminals, demands, reduced, cert):
    """Independently inspect every geodesic/intersection/charging assertion."""
    indexed = {e: 1 << i for i, e in enumerate(sorted(graph))}
    path_sets = []
    for path in cert["pieces"]:
        es = frozenset(edge(u, v) for u, v in zip(path, path[1:]))
        key = (sum((graph[e] for e in es), Fraction()), sum(indexed[e] for e in es))
        # A pair connector is a shortest path; this uses independent edge-subset enumeration.
        expected, actual = lex_connector(graph, (path[0], path[-1]))
        assert key == expected and es == actual
        path_sets.append((set(path), es))
    endpoints = set()
    for (vs1, es1), (vs2, es2) in combinations(path_sets, 2):
        common_v, common_e = vs1 & vs2, es1 & es2
        if common_v:
            assert connects(common_e, common_v)
            adj = neighbors(common_e)
            end = {v for v in common_v if len(adj.get(v, ())) <= 1}
            assert len(end) <= 2
            endpoints.update(end)
    marked = set(terminals) | set(cert["branch_markers"])
    ua = neighbors(cert["union"])
    assert all(v in marked or v in endpoints for v in ua if len(ua[v]) >= 3)
    assert signature(reduced, demands) == signature(graph, demands)
    assert sum(reduced.values(), Fraction()) <= sum(graph.values(), Fraction())
    p = sum(2 * len(s) - 3 for s in demands)
    b = sum(len(s) - 2 for s in demands)
    B = len(terminals) + b + p * (p - 1)
    assert len(set(terminals) | set(neighbors(reduced))) <= B
    return {"demands": len(demands), "pieces": len(path_sets),
            "input_vertices": len(set(terminals) | set(neighbors(graph))),
            "output_vertices": len(set(terminals) | set(neighbors(reduced))),
            "vertex_bound": B}


def steiner_dp(graph, terminals):
    """Independent Dreyfus--Wagner subset recurrence for exact verification."""
    terminals = list(terminals)
    if len(terminals) < 2:
        return Fraction()
    vertices = sorted(set(neighbors(graph)) | set(terminals))
    pos = {v: i for i, v in enumerate(vertices)}
    N = len(vertices)
    inf = None
    dist = [[inf] * N for _ in range(N)]
    for i in range(N):
        dist[i][i] = Fraction()
    for (u, v), w in graph.items():
        dist[pos[u]][pos[v]] = dist[pos[v]][pos[u]] = w
    for k in range(N):
        for i in range(N):
            for j in range(N):
                if dist[i][k] is not None and dist[k][j] is not None:
                    x = dist[i][k] + dist[k][j]
                    if dist[i][j] is None or x < dist[i][j]:
                        dist[i][j] = x
    dp = {}
    for mask in range(1, 1 << len(terminals)):
        if mask & (mask - 1) == 0:
            t = terminals[mask.bit_length() - 1]
            dp[mask] = dist[pos[t]].copy()
            continue
        merge = [None] * N
        sub = (mask - 1) & mask
        while sub:
            rest = mask ^ sub
            if rest:
                for v in range(N):
                    if dp[sub][v] is not None and dp[rest][v] is not None:
                        z = dp[sub][v] + dp[rest][v]
                        if merge[v] is None or z < merge[v]:
                            merge[v] = z
            sub = (sub - 1) & mask
        dp[mask] = [min((merge[u] + dist[u][v] for u in range(N)
                        if merge[u] is not None and dist[u][v] is not None), default=None)
                    for v in range(N)]
    return min((x for x in dp[(1 << len(terminals)) - 1] if x is not None), default=None)

