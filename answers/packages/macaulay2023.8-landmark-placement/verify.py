"""Synthetic round trips, perturbations, rank failures, and exhaustive small tree profiles."""

from itertools import combinations, product

import numpy as np

from placement import LandmarkPanel, distance, hull_coordinates


def hyperbolic_checks():
    rng = np.random.default_rng(247)
    exact = noisy = 0
    for dim, extra in product((1, 2, 3, 5), (0, 2)):
        for _ in range(30):
            anchors = rng.normal(scale=0.45, size=(1 + dim + extra, dim))
            panel = LandmarkPanel(anchors)
            z = rng.normal(scale=0.4, size=dim)
            d = np.array([distance(z, p) for p in anchors])
            assert np.allclose(panel.estimate(d), z, atol=1e-10)
            exact += 1
            for eps in (1e-4, 0.01):
                obs = np.maximum(0.0, d + rng.uniform(-eps, eps, size=len(d)))
                pred = panel.estimate(obs)
                err = distance(z, pred)
                radius = panel.error_radius(obs, np.full(len(d), eps))
                assert err <= radius + 5e-8
                noisy += 1
    a = np.array([[0.0, 0.0], [1.0, 0.0], [-0.6, 0.0]])
    for z in ([0.2, 1.7], [0.2, -1.7]):
        d = np.array([distance(z, p) for p in a])
        assert np.allclose(d, [distance([0.2, 1.7], p) for p in a])
    try:
        LandmarkPanel(a)
    except ValueError:
        pass
    else:
        raise AssertionError("a line cannot resolve the full hyperbolic plane")
    print(f"{exact} exact round trips and {noisy} noisy radius checks passed.")
    print("middle-anchor offset | smallest singular value | radius (distance tolerance 0.001)")
    for offset in (1.0, 0.1, 0.01):
        points = a.copy()
        points[1, 1] = offset
        p = LandmarkPanel(points)
        d = np.array([distance(np.array([0.3, 0.5]), v) for v in points])
        print(f"{offset:>19g} | {p.sigma_min:>23.6f} | {p.error_radius(d, np.full(3, .001)):.6f}")


def tree_checks():
    # A non-star eight-leaf tree with unequal edge lengths. Subdivision includes
    # pendant-edge interiors as candidate attachments in addition to all vertices.
    edges = [(0, 8), (1, 8), (8, 9), (2, 9), (9, 10), (3, 10), (10, 11),
             (4, 11), (11, 12), (5, 12), (12, 13), (6, 13), (7, 13)]
    n = 14 + len(edges)
    d = np.full((n, n), np.inf)
    np.fill_diagonal(d, 0)
    for j, (a, b) in enumerate(edges):
        mid = 14 + j
        length = 1 + j % 3
        d[a, mid] = d[mid, a] = length
        d[b, mid] = d[mid, b] = length
    for k in range(n):
        d = np.minimum(d, d[:, [k]] + d[[k], :])
    total = 0
    for anchors in combinations(range(8), 3):
        anchors = list(anchors)
        matrix = d[np.ix_(anchors, anchors)]
        gates = []
        reports = []
        for p in range(n):
            y = d[p, anchors] + 0.75
            i, j, s, h = hull_coordinates(matrix, y)
            a, b = anchors[i], anchors[j]
            gate, = np.where((d[a] == s) & (d[a] + d[b] == d[a,b]))[0]
            assert h == .75 + d[p, gate]
            assert np.all(d[gate,anchors] + h == y)
            gates.append((gate, h))
            reports.append(y)
        for p, q in combinations(range(n), 2):
            g, h = gates[p]
            u, k = gates[q]
            assert np.max(np.abs(reports[p] - reports[q])) == d[g,u] + abs(h-k)
            total += 1
    print(f"{total:,} tree profile-pair identities verified.")


if __name__ == "__main__":
    hyperbolic_checks()
    tree_checks()
