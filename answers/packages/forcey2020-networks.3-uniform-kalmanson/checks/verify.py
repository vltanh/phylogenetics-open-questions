#!/usr/bin/env python3
"""Independent finite verification of forest and circuit identities."""
from fractions import Fraction
from itertools import combinations, product
import json
from math import prod
from pathlib import Path

from classify_uniform import (adjacency, crossing_linkage, extend_linkage,
                              pairing_sums, path_avoiding, resistance_matrix)


def components(n, edges):
    parent = list(range(n))

    def root(v):
        while parent[v] != v:
            parent[v] = parent[parent[v]]
            v = parent[v]
        return v

    cyclic = False
    for u, v in edges:
        u, v = root(u), root(v)
        if u == v:
            cyclic = True
        else:
            parent[u] = v
    labels = tuple(root(v) for v in range(n))
    return labels, cyclic


def spanning_objects(n, edges):
    trees = []
    forests = []
    for k, target in ((n - 1, trees), (n - 2, forests)):
        for indices in combinations(range(len(edges)), k):
            labels, cyclic = components(n, [edges[i] for i in indices])
            if not cyclic and len(set(labels)) == n - k:
                target.append((indices, labels))
    return trees, forests


def pairing(labels, a, b, c, d):
    return labels[a] == labels[b] and labels[c] == labels[d] and labels[a] != labels[c]


def check_weighted_identity(n, edges, trees, forests, weights, quartet):
    tau = sum(prod(weights[i] for i in indices) for indices, _ in trees)
    weighted = [(prod(weights[i] for i in indices), labels) for indices, labels in forests]
    r = resistance_matrix(n, edges, weights)
    # Kirchhoff's two-forest formula is checked independently of the voltage solver.
    for x, y in combinations(range(n), 2):
        numerator = sum(w for w, labels in weighted if labels[x] != labels[y])
        assert r[x][y] == numerator / tau
    a, b, c, d = quartet
    z1 = sum(w for w, labels in weighted if pairing(labels, a, b, c, d))
    zx = sum(w for w, labels in weighted if pairing(labels, a, c, b, d))
    z2 = sum(w for w, labels in weighted if pairing(labels, a, d, b, c))
    s1, sx, s2 = pairing_sums(r, quartet)
    assert sx - s1 == 2 * (z1 - zx) / tau
    assert sx - s2 == 2 * (z2 - zx) / tau
    assert (sx >= s1 and sx >= s2) == (zx <= z1 and zx <= z2)
    return r


def verify_boolean_identity():
    count = 0
    for a, b, c, d in product((0, 1), repeat=4):
        sep = lambda x, y: int(x != y)
        p = lambda x, y, z, w: int(x == y and z == w and x != z)
        assert sep(a, c) + sep(b, d) - sep(a, b) - sep(c, d) == 2 * (
            p(a, b, c, d) - p(a, c, b, d))
        assert sep(a, c) + sep(b, d) - sep(a, d) - sep(b, c) == 2 * (
            p(a, d, b, c) - p(a, c, b, d))
        count += 1
    return count


def run():
    counts = {"boolean_assignments": verify_boolean_identity(),
              "connected_graphs": {}, "ordered_quartets": 0,
              "crossing_linkages": 0, "noncrossing_quartets": 0,
              "exact_laplacian_weightings": 0, "strict_witnesses": 0}
    for n in (4, 5):
        complete = tuple(combinations(range(n), 2))
        graph_count = 0
        for mask in range(1 << len(complete)):
            edges = tuple(e for i, e in enumerate(complete) if mask & (1 << i))
            adj = adjacency(n, edges)
            if any(path_avoiding(adj, 0, v) is None for v in range(n)):
                continue
            graph_count += 1
            trees, forests = spanning_objects(n, edges)
            assert len(forests) <= 2 ** len(edges)
            assert all(len(indices) == n - 2 for indices, _ in forests)
            weights = [Fraction(i + 1, 3) for i in range(len(edges))]
            r = check_weighted_identity(n, edges, trees, forests, weights, (0, 1, 2, 3))
            counts["exact_laplacian_weightings"] += 1
            for a, b, c, d in combinations(range(n), 4):
                for quartet in ((a, b, c, d), (a, c, b, d), (a, b, d, c)):
                    counts["ordered_quartets"] += 1
                    a0, b0, c0, d0 = quartet
                    linkage = crossing_linkage(adj, *quartet)
                    crossing_forests = [indices for indices, labels in forests
                                        if pairing(labels, a0, c0, b0, d0)]
                    assert bool(linkage) == bool(crossing_forests)
                    if not linkage:
                        counts["noncrossing_quartets"] += 1
                        s1, sx, s2 = pairing_sums(r, quartet)
                        assert sx >= max(s1, s2)
                        continue
                    counts["crossing_linkages"] += 1
                    forest = extend_linkage(n, edges, linkage)
                    labels, cyclic = components(n, forest)
                    assert not cyclic and len(set(labels)) == 2 and len(forest) == n - 2
                    assert pairing(labels, a0, c0, b0, d0)
                    epsilon = Fraction(1, 2 ** len(edges) + 1)
                    weights_w = [Fraction(1) if edge in forest else epsilon for edge in edges]
                    rw = check_weighted_identity(n, edges, trees, forests, weights_w, quartet)
                    counts["exact_laplacian_weightings"] += 1
                    s1, sx, s2 = pairing_sums(rw, quartet)
                    assert sx < min(s1, s2)
                    for indices, _ in forests:
                        f = frozenset(edges[i] for i in indices)
                        w = prod(weights_w[i] for i in indices)
                        assert w == 1 if f == forest else w <= epsilon
                    counts["strict_witnesses"] += 1
        counts["connected_graphs"][str(n)] = graph_count

    # Fixed-weight versus weight-uniform distinction.
    k4 = tuple(combinations(range(4), 2))
    r = resistance_matrix(4, k4, [Fraction(1)] * 6)
    assert all(r[i][j] == Fraction(1, 2) for i, j in combinations(range(4), 2))
    assert pairing_sums(r, (0, 1, 2, 3)) == (1, 1, 1)
    assert crossing_linkage(adjacency(4, k4), 0, 1, 2, 3)
    counts["equal_weight_K4_Kalmanson_but_not_uniform"] = True
    counts["status"] = "PASS"
    return counts


if __name__ == "__main__":
    result = run()
    text = json.dumps(result, indent=2, sort_keys=True) + "\n"
    assert text == Path(__file__).with_name("results.json").read_text()
    print(text, end="")
