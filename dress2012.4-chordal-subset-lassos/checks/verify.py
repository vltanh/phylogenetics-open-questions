#!/usr/bin/env python3
"""Exhaustive small graph checks; independent of the all-size paper proof."""
import itertools
import json
import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lasso import (complete, cords_from_subsets, pair, perfect_elimination_order,
                   recognize, solve)


def adjacency(edges):
    adj = {}
    for a, b in edges:
        adj.setdefault(a, set()).add(b)
        adj.setdefault(b, set()).add(a)
    return adj


def parts_at(adj, v, n):
    out = []
    for first in adj[v]:
        found, todo = set(), [(first, v)]
        while todo:
            a, parent = todo.pop()
            if a < n:
                found.add(a)
            todo.extend((b, a) for b in adj[a] if b != parent)
        out.append(found)
    return out


def directly_chordal(graph):
    active = set(range(len(graph)))
    while active:
        for x in sorted(active):
            neighbors = graph[x] & active
            if all(b in graph[a] for a, b in itertools.combinations(neighbors, 2)):
                active.remove(x)
                break
        else:
            return False
    return True


def is_cover(graph, parts):
    return all(any(b in graph[a] for a in p for b in q)
               for blocks in parts.values()
               for p, q in itertools.combinations(blocks, 2))


def is_triplet_cover(graph, parts):
    return all(any(b in graph[a] and c in graph[a] and c in graph[b]
                   for a, b, c in itertools.product(*blocks))
               for blocks in parts.values())


def metric(n, edges, zero_pendants=False):
    weights = {pair(a, b): (0 if zero_pendants and min(a, b) < n
                            else 1 + (7 * min(a, b) + 11 * max(a, b)) % 13)
               for a, b in edges}
    return distances(n, edges, weights)


def distances(n, edges, weights):
    adj = adjacency(edges)
    result = {}
    for x in range(n):
        todo = [(x, -1, 0)]
        while todo:
            v, p, d = todo.pop()
            if v < n and v != x:
                result[pair(x, v)] = d
            todo.extend((w, v, d + weights[pair(v, w)]) for w in adj[v] if w != p)
    return result


def verify_certificate(n, edges, graph, parts, certificate):
    selected = {tuple(p) for p in certificate["selected"]}
    assert len(selected) == 2 * n - 3
    assert all(b in graph[a] for a, b in selected)
    supports = certificate["supports"]
    assert {row["interior"] for row in supports} == set(parts)
    assert len(supports) == n - 2
    for row in supports:
        triple = row["triple"]
        assert len(set(triple)) == 3
        assert all(b in graph[a] for a, b in itertools.combinations(triple, 2))
        assert all(len(block & set(triple)) == 1 for block in parts[row["interior"]])
    full = metric(n, edges)
    known = set(selected)
    for row in certificate["shelling"]:
        target = tuple(row["pair"])
        (a, b), (c, d) = row["quartet"]
        assert len({a, b, c, d}) == 4
        assert target not in known
        needed = {pair(x, y) for x, y in itertools.combinations((a, b, c, d), 2)}
        assert needed - {target} <= known
        assert full[pair(a, b)] + full[pair(c, d)] < full[pair(a, c)] + full[pair(b, d)]
        assert full[pair(a, c)] + full[pair(b, d)] == full[pair(a, d)] + full[pair(b, c)]
        known.add(target)
    assert known == set(itertools.combinations(range(n), 2))
    for zero in (False, True):
        full = metric(n, edges, zero)
        observed = {p: full[p] for p in selected}
        assert complete(certificate, observed) == full


def shapes(n):
    # Every unlabelled binary tree shape through six leaves occurs here.
    if n == 3:
        return [[(3, 0), (3, 1), (3, 2)]]
    path = [(n + i, n + i + 1) for i in range(n - 3)]
    path += [(n, 0), (n, 1), (2 * n - 3, n - 2), (2 * n - 3, n - 1)]
    path += [(n + i, i + 1) for i in range(1, n - 3)]
    if n == 6:
        balanced = [(6, 7), (6, 8), (6, 9), (7, 0), (7, 1),
                    (8, 2), (8, 3), (9, 4), (9, 5)]
        return [path, balanced]
    return [path]


def main():
    counts = []
    for n in range(3, 7):
        pairs = list(itertools.combinations(range(n), 2))
        trees = shapes(n)
        parts = [{v: parts_at(adjacency(edges), v, n)
                  for v in adjacency(edges) if v >= n} for edges in trees]
        chordal_count, cover_counts = 0, [0] * len(trees)
        for mask in range(1 << len(pairs)):
            graph = [set() for _ in range(n)]
            cords = []
            for i, (a, b) in enumerate(pairs):
                if mask >> i & 1:
                    graph[a].add(b); graph[b].add(a)
                    cords.append((a, b))
            chordal = directly_chordal(graph)
            assert (perfect_elimination_order(graph) is not None) == chordal
            if not chordal:
                continue
            chordal_count += 1
            for i, (edges, branch_parts) in enumerate(zip(trees, parts)):
                cover = is_cover(graph, branch_parts)
                assert is_triplet_cover(graph, branch_parts) == cover
                certificate = recognize(n, edges, cords)
                assert (certificate is not None) == cover
                if certificate is not None:
                    verify_certificate(n, edges, graph, branch_parts, certificate)
                    cover_counts[i] += 1
        counts.append({"taxa": n, "graphs": 1 << len(pairs),
                       "chordal_graphs": chordal_count,
                       "tree_shapes": len(trees), "covers": cover_counts})
    chain_cases = []
    for n in (4, 8, 16, 32, 64):
        edges = shapes(n)[0]
        subsets = [range(i, i + 4) for i in range(n - 3)]
        cords = cords_from_subsets(n, subsets)
        graph = [set() for _ in range(n)]
        for a, b in cords:
            graph[a].add(b); graph[b].add(a)
        parts = {v: parts_at(adjacency(edges), v, n) for v in adjacency(edges) if v >= n}
        certificate = solve(n, edges, subsets)
        assert certificate is not None
        verify_certificate(n, edges, graph, parts, certificate)
        chain_cases.append({"taxa": n, "quartets": n - 3,
                            "observed_cords": len(cords), "selected": 2 * n - 3})

    blowup_cases = []
    for m in range(4, 21, 2):
        macro = shapes(m)[0]
        macro_adj = adjacency(macro)
        def vertex(a):
            return 3 * m + a if a < m else m + a
        edges = [(vertex(a), vertex(b)) for a, b in macro]
        edges += [(3 * m + i, 2 * i + j) for i in range(m) for j in range(2)]
        subsets = [[2 * i, 2 * i + 1, 2 * ((i + 1) % m), 2 * ((i + 1) % m) + 1]
                   for i in range(m)]
        cords = cords_from_subsets(2 * m, subsets)
        graph = [set() for _ in range(2 * m)]
        for a, b in cords:
            graph[a].add(b); graph[b].add(a)
        parts = {v: parts_at(adjacency(edges), v, 2 * m)
                 for v in adjacency(edges) if v >= 2 * m}
        assert is_cover(graph, parts)
        assert not is_triplet_cover(graph, parts)
        assert not directly_chordal(graph)
        before = {pair(a, b): 5 for a, b in edges}
        after = dict(before)
        for i in range(m):
            neighbor, = macro_adj[i]
            after[pair(vertex(i), vertex(neighbor))] += 1 if i % 2 == 0 else -1
        d0, d1 = distances(2 * m, edges, before), distances(2 * m, edges, after)
        assert all(d0[p] == d1[p] for p in cords)
        assert d0 != d1
        try:
            solve(2 * m, edges, subsets)
        except ValueError as exc:
            assert "not chordal" in str(exc)
        else:
            raise AssertionError("nonchordal input was incorrectly decided")
        blowup_cases.append({"macro_taxa": m, "taxa": 2 * m, "quartets": m,
                             "observed_cords": len(cords), "different_metrics": True})
    result = {"exhaustive": counts, "quartet_chains": chain_cases,
              "nonchordal_quartet_blowups": blowup_cases, "lean_compiled": False}
    (ROOT / "checks" / "verification.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
