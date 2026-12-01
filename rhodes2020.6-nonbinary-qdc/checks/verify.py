#!/usr/bin/env python3
"""Independent finite checks of the cutoff, metric, and nonbinary decoder."""
from __future__ import annotations

import json
import sys
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "algorithm"))
from qdc import additive_tree, call_set, distance_from_calls, quartet_matchings, tree_distance, tree_splits


def binary_trees(n):
    trees = [{0: {-1: 1}, 1: {-1: 1}, 2: {-1: 1}, -1: {0: 1, 1: 1, 2: 1}}]
    for leaf in range(3, n):
        new = []
        internal = -leaf + 1
        for old in trees:
            for u, v in [(u, v) for u in old for v in old[u] if u < v]:
                t = {x: dict(adj) for x, adj in old.items()}
                del t[u][v]
                del t[v][u]
                t[internal] = {u: 1, v: 1, leaf: 1}
                t[u][internal] = t[v][internal] = 1
                t[leaf] = {internal: 1}
                new.append(t)
        trees = new
    return trees


def contract(tree, edge):
    u, v = edge
    t = {x: dict(adj) for x, adj in tree.items()}
    for z in list(t[v]):
        del t[z][v]
        if z != u:
            t[z][u] = 1
            t[u][z] = 1
    del t[v]
    return t


def all_nonbinary_trees(n):
    seen = {}
    pending = binary_trees(n)
    while pending:
        t = pending.pop()
        key = tree_splits(t, range(n))
        if key in seen:
            continue
        seen[key] = t
        pending.extend(contract(t, (u, v)) for u in t for v in t[u] if u < v < 0)
    return list(seen.values())


def true_call(tree, quartet):
    sums = [sum(tree_distance(tree, a, b) for a, b in matching)
            for matching in quartet_matchings(quartet)]
    if len(set(sums)) == 1:
        return frozenset()
    minimum = min(sums)
    assert sums.count(minimum) == 1
    return frozenset([sums.index(minimum)])


def component_size(tree, source, blocked, taxa):
    stack = [(source, blocked)]
    count = 0
    while stack:
        node, parent = stack.pop()
        count += node in taxa
        stack.extend((v, node) for v in tree[node] if v != parent)
    return count


def quartet_edge_metric(tree, taxa):
    weighted = {v: {} for v in tree}
    for u in tree:
        for v in tree[u]:
            if u >= v:
                continue
            total = 0
            for endpoint, other in [(u, v), (v, u)]:
                sizes = [component_size(tree, z, endpoint, taxa) for z in tree[endpoint] if z != other]
                total += sum(a * b for a, b in combinations(sizes, 2))
            assert total > 0
            weighted[u][v] = weighted[v][u] = total
    return weighted


def cutoff_checks():
    tested = 0
    # Exact rational grid includes endpoints, ties, false-call exclusions,
    # and inputs that are distributions rather than arbitrary vectors.
    for gap in [F(k, 12) for k in range(13)]:
        law = (F(1, 3) + 2 * gap / 3, F(1, 3) - gap / 3, F(1, 3) - gap / 3)
        for epsilon in [F(k, 24) for k in range(7)]:
            for a in range(25):
                for b in range(25 - a):
                    empirical = (F(a, 24), F(b, 24), F(24 - a - b, 24))
                    if max(abs(x - y) for x, y in zip(law, empirical)) <= epsilon:
                        selected = call_set(empirical, epsilon)
                        assert selected <= {0}
                        if gap > 3 * epsilon:
                            assert selected == {0}
                        if gap == 0:
                            assert not selected
                        tested += 1
        if gap:
            star = (F(1, 3),) * 3
            midpoint = tuple((a + b) / 2 for a, b in zip(star, law))
            assert max(abs(a - b) for a, b in zip(midpoint, star)) == gap / 3
            assert max(abs(a - b) for a, b in zip(midpoint, law)) == gap / 3
            assert not call_set(midpoint, gap / 3)
    return tested


def main():
    result = {"cutoff_cases": cutoff_checks(), "nonbinary_trees": {}}
    expected = {4: 4, 5: 26, 6: 236, 7: 2752}
    for n in range(4, 8):
        taxa = tuple(range(n))
        trees = all_nonbinary_trees(n)
        assert len(trees) == expected[n]
        for tree in trees:
            calls = {q: true_call(tree, q) for q in combinations(taxa, 4)}
            d = distance_from_calls(taxa, calls)
            weighted = quartet_edge_metric(tree, set(taxa))
            assert all(tree_distance(weighted, a, b) == d[a][b] for a, b in combinations(taxa, 2))
            reconstructed = additive_tree(d)
            assert tree_splits(reconstructed, taxa) == tree_splits(tree, taxa)
            # Synthetic exact frequencies have gap 1/2 on every resolved
            # quartet; this checks the complete classify/metric/tree pipeline.
            empirical = {q: (tuple(F(2, 3) if i in c else F(1, 6) for i in range(3))
                              if c else (F(1, 3),) * 3) for q, c in calls.items()}
            recovered = {q: call_set(p, F(1, 8)) for q, p in empirical.items()}
            assert recovered == calls
        result["nonbinary_trees"][str(n)] = len(trees)
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
