#!/usr/bin/env python3
"""Verify anchored spanning paths, sharp noise, and ordinary MST conversion."""

from itertools import combinations, permutations, product
import json
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
from encoding_mst import leaf_metric_mst, nearest_regions, reconstruct


def matrix(n, entries):
    d = [[0] * n for _ in range(n)]
    for (i, j), value in zip(combinations(range(n), 2), entries, strict=True):
        d[i][j] = d[j][i] = value
    return d


def twice_anchored(d, anchor, i, j):
    return d[anchor][i] + d[anchor][j] - d[i][j]


def greedy_path(w, order):
    return all(
        w(a, b) == max(w(a, x) for x in order[i + 1:])
        for i, (a, b) in enumerate(zip(order, order[1:]))
    )


def threshold_intervals(w, order):
    return all(w(x, z) <= min(w(x, y), w(y, z))
               for x, y, z in combinations(order, 3))


def optimum_spanning_weight(w, labels):
    # Enumerate every edge basis of the required cardinality, without a greedy proof.
    scores = []
    for edges in combinations(list(combinations(labels, 2)), len(labels) - 1):
        blocks = [{x} for x in labels]
        for a, b in edges:
            left = next(s for s in blocks if a in s)
            right = next(s for s in blocks if b in s)
            if left == right:
                break
            blocks.remove(left)
            blocks.remove(right)
            blocks.append(left | right)
        else:
            assert len(blocks) == 1
            scores.append(sum(w(a, b) for a, b in edges))
    return max(scores)


def path_weight(w, order):
    return sum(w(a, b) for a, b in zip(order, order[1:]))


def verify_heredity():
    count = 0
    ultrametric = 0
    for entries in product(range(3), repeat=6):
        g = matrix(4, entries)

        def w(a, b):
            return g[a][b]

        condition = all(w(x, z) >= min(w(x, y), w(y, z))
                        for x, y, z in permutations(range(4), 3))
        all_triples = True
        for subset in combinations(range(4), 3):
            opt = optimum_spanning_weight(w, subset)
            all_triples &= all(path_weight(w, p) == opt for p in permutations(subset)
                               if greedy_path(w, p))
        assert condition == all_triples
        if condition:
            ultrametric += 1
            opt = optimum_spanning_weight(w, tuple(range(4)))
            for p in permutations(range(4)):
                assert greedy_path(w, p) == threshold_intervals(w, p) == (path_weight(w, p) == opt)
                count += 1
    return ultrametric, count


def strictly_metric(d):
    return all(0 < d[i][j] < d[i][k] + d[k][j]
               for i, j, k in permutations(range(len(d)), 3))


def quartet_crossing(d, order):
    a, b, c, e = order
    return d[a][c] + d[b][e] >= max(d[a][b] + d[c][e], d[a][e] + d[b][c])


def verify_noise_and_counterexamples():
    d = matrix(4, (6, 10, 10, 10, 10, 6))
    checks = 0
    for perturbation in product((-1, 0, 1), repeat=6):
        changed = matrix(4, (d[i][j] + e for (i, j), e in
                             zip(combinations(range(4), 2), perturbation, strict=True)))
        for anchor, *tail in permutations(range(4)):
            if greedy_path(lambda x, y: twice_anchored(changed, anchor, x, y), tail):
                assert quartet_crossing(d, (anchor, *reversed(tail)))
                checks += 1
    boundary = matrix(4, (5, 6, 5, 5, 6, 5))
    assert strictly_metric(boundary)
    assert greedy_path(lambda x, y: twice_anchored(boundary, 0, x, y), (2, 1, 3))
    assert not quartet_crossing(matrix(4, (4, 6, 6, 6, 6, 4)), (0, 3, 1, 2))
    kalmanson = matrix(4, (4, 5, 3, 3, 5, 4))
    assert strictly_metric(kalmanson)
    assert quartet_crossing(kalmanson, (0, 1, 2, 3))
    assert greedy_path(lambda x, y: twice_anchored(kalmanson, 0, x, y), (2, 1, 3))
    assert not quartet_crossing(kalmanson, (0, 3, 1, 2))
    ring = matrix(5, (4, 4, 4, 4, 5, 7, 5, 5, 7, 5))

    def rw(x, y):
        return twice_anchored(ring, 0, x, y)

    assert strictly_metric(ring)
    assert all(path_weight(rw, p) == 9 for p in permutations(range(1, 5)) if greedy_path(rw, p))
    assert rw(1, 3) < min(rw(1, 2), rw(2, 3))
    return checks


def tree_from_edges(edges):
    tree = [dict() for _ in range(1 + max(max(a, b) for a, b, _ in edges))]
    for a, b, w in edges:
        tree[a][b] = tree[b][a] = w
    return tree


def tree_distances(tree):
    distances = []
    for start in range(len(tree)):
        row = [0] * len(tree)
        stack = [(start, -1, 0)]
        while stack:
            u, parent, value = stack.pop()
            row[u] = value
            for v, edge in tree[u].items():
                if v != parent:
                    stack.append((v, u, value + edge))
        distances.append(row)
    return distances


def random_phylogeny(n, rng):
    edges = [(0, n, rng.randint(1, 7)), (1, n, rng.randint(1, 7)), (2, n, rng.randint(1, 7))]
    for leaf in range(3, n):
        if rng.random() < 0.3:
            node = rng.randint(n, n + sum(a >= n and b >= n for a, b, _ in edges))
            edges.append((leaf, node, rng.randint(1, 7)))
            continue
        node = n + 1 + sum(a >= n and b >= n for a, b, _ in edges)
        a, b, _ = edges.pop(rng.randrange(len(edges)))
        edges.extend((v, node, rng.randint(1, 7)) for v in (a, b, leaf))
    return tree_from_edges(edges)


def mst_weight_prim(d, n):
    visited = {0}
    total = 0
    nearest = d[0][:n]
    while len(visited) < n:
        current = min((u for u in range(n) if u not in visited), key=nearest.__getitem__)
        total += nearest[current]
        visited.add(current)
        nearest = [min(w, d[current][u]) for u, w in enumerate(nearest)]
    return total


def verify_encoded_mst():
    rng = Random(32649)
    checked = 0
    for n in range(4, 13):
        for _ in range(24):
            d = tree_distances(random_phylogeny(n, rng))
            order = rng.sample(range(n), 2)
            anchor = order[0]
            while len(order) < n:
                unvisited = set(range(n)).difference(order)
                order.append(max(unvisited, key=lambda v: twice_anchored(d, anchor, order[-1], v)))
            order = [anchor, *reversed(order[1:])]
            tree = reconstruct(order, [d[anchor][v] for v in order[1:]],
                               [d[u][v] for u, v in zip(order[1:], order[2:])])
            restored = tree_distances(tree)
            for u in range(n):
                assert restored[u][:n] == d[u][:n]
            assert nearest_regions(tree, n) == [
                min((dist, leaf) for leaf, dist in enumerate(row[:n])) for row in restored
            ]
            edges = leaf_metric_mst(tree, n)
            assert all(w == d[u][v] for u, v, w in edges)
            assert sum(w for _, _, w in edges) == mst_weight_prim(d, n)
            checked += 1

    double_star = tree_from_edges(
        [(8, 9, 2)] + [(u, 8, 1 if u == 0 else 3) for u in range(4)]
        + [(u, 9, 1 if u == 4 else 3) for u in range(4, 8)]
    )
    assert set(leaf_metric_mst(double_star, 8)) == {
        (0, 1, 4), (0, 2, 4), (0, 3, 4), (0, 4, 4), (4, 5, 4), (4, 6, 4), (4, 7, 4)
    }
    return checked


def main():
    ultra, orders = verify_heredity()
    print(json.dumps({
        "similarity_matrices": 3**6,
        "ultrametric_matrices": ultra,
        "ultrametric_permutation_checks": orders,
        "noisy_quartet_runs": verify_noise_and_counterexamples(),
        "encoded_mst_checks": verify_encoded_mst(),
    }, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
