"""Check exact fits, tolerance boundaries and geometric examples."""

import json
import sys
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
from pendant_tolerance import Backbone, Fit, edge_fit, grow, tolerance_path


def component_distances(edges, start, forbidden=-1):
    neighbors = {}
    for edge, (u, v, length) in enumerate(edges):
        if edge == forbidden:
            continue
        neighbors.setdefault(u, []).append((v, F(length)))
        neighbors.setdefault(v, []).append((u, F(length)))
    result = {start: F(0)}
    pending = [start]
    for node in pending:
        for child, length in neighbors.get(node, ()):
            if child not in result:
                result[child] = result[node] + length
                pending.append(child)
    return result


def brute_terms(edges, edge, observations):
    start, _, _ = edges[edge]
    distances = component_distances(edges, start)
    positive_side = component_distances(edges, start, forbidden=edge)
    return [(F(w), F(d) - distances[leaf], 1 if leaf in positive_side else -1)
            for leaf, (d, w) in observations.items()]


def assert_quadratic_and_fit():
    counts = Counter()
    for edges in (
        ((0, 1, 2),),
        ((0, 1, 0),),
        ((2, 10, 1), (10, 0, 2), (1, 10, 0)),
        ((10, 0, 1), (11, 10, 3), (1, 10, 2), (11, 2, 1), (3, 11, 2)),
    ):
        tree = Backbone(edges)
        leaves = sorted(tree.leaves)
        for entries in product(((-1, 0), (-1, 1), (1, 2), (4, 1)), repeat=len(leaves)):
            query = dict(zip(leaves, entries))
            for edge, length, quad in tree.quadratics(query):
                terms = brute_terms(edges, edge, query)
                fit = edge_fit(quad, length, edge)
                t, h = fit.location, fit.height
                assert 0 <= t <= length and h >= 0
                assert fit.residual == sum(w * (r - s * t - h) ** 2 for w, r, s in terms)
                assert fit.residual >= 0
                grad_x = sum(2 * w * s * (s * t + h - r) for w, r, s in terms)
                grad_h = sum(2 * w * (s * t + h - r) for w, r, s in terms)
                for endpoint in (0, length):
                    assert grad_x * (endpoint - t) >= 0
                assert grad_h >= 0 and grad_h * h == 0
                counts["optimality_certificates"] += 1

                weight = sum(w for w, _, _ in terms)
                signed = sum(w * s for w, _, s in terms)
                if not weight:
                    assert h == 0
                    counts["degenerate_pendant_ties"] += 1
                elif abs(signed) == weight:
                    mean = sum(w * r for w, r, _ in terms) / weight
                    expected = max(F(0), mean - length) if signed > 0 else max(F(0), mean)
                    assert h == expected
                    counts["degenerate_pendant_ties"] += 1

                for position, height in product((0, length / 3, length), (0, F(1, 2), 4)):
                    assert quad.value(position, height) == sum(
                        w * (r - s * position - height) ** 2 for w, r, s in terms
                    )
                    counts["moment_expansions"] += 1
    return counts


def assert_tolerance():
    total = Counter()
    for values in product(product(range(3), repeat=2), repeat=4):
        candidates = {x: Fit(F(q), F(h), 0, F(0)) for x, (q, h) in enumerate(values)}
        path = tolerance_path(candidates)
        qstar = min(q for q, _ in values)
        for gap in (F(0), F(1, 2), F(1), F(3, 2), F(2), F(3)):
            observed = next(x for threshold, x in reversed(path) if threshold <= gap)
            expected = min((h, x) for x, (q, h) in enumerate(values)
                           if q - qstar <= gap)[1]
            assert observed == expected
            total["tolerance_path_queries"] += 1
    return total


def assert_sparse_span():
    total = Counter()
    # The unit star is subdivided at half units for an independent finite check.
    edges = ((0, 4, F(1, 2)), (4, 1, F(1, 2)), (0, 5, F(1, 2)),
             (5, 2, F(1, 2)), (0, 6, F(1, 2)), (6, 3, F(1, 2)))
    tree = Backbone(edges)
    distances = [component_distances(edges, start) for start in range(7)]
    for size in range(1, 4):
        for observed in combinations(tree.leaves, size):
            span = set(observed)
            for i, j in combinations(observed, 2):
                span.update(v for v in range(7)
                            if distances[i][v] + distances[v][j] == distances[i][j])
            projection = [min(span, key=distances[v].get) for v in range(7)]
            for true_point, height in product(range(7), (F(0), F(1, 2), F(1), F(3, 2))):
                anchor = projection[true_point]
                offset = height + distances[true_point][anchor]
                radius = max(distances[v][anchor] for v in range(7) if projection[v] == anchor)
                expected = max(F(0), offset - radius)
                query = {i: (height + distances[true_point][i], 1) for i in observed}
                result = tree.fit(query)
                assert result.residual == 0 and result.height == expected
                total["sparse_shortest_pendant_cases"] += 1
                for p, h in product(range(7), (F(0), F(1, 2), F(1), F(3, 2))):
                    exact = all(h + distances[p][i] == query[i][0] for i in observed)
                    assert exact == (
                        projection[p] == anchor and h + distances[p][anchor] == offset
                    )
                    total["projection_fiber_checks"] += 1
    return total


def assert_growth():
    true_edges = ((0, 5, 1), (1, 5, 2), (5, 6, 3),
                  (2, 6, 2), (6, 7, 1), (3, 7, 3), (4, 7, 1))
    truth = {
        (i, j): (component_distances(true_edges, i)[j], 1)
        for i, j in combinations(range(5), 2)
    }
    total = Counter()
    for seed in combinations(range(5), 2):
        for tolerance in (0, 1, 100):
            inferred, history = grow(5, truth, seed, tolerance)
            assert len(history) == 3 and all(fit.residual == 0 for _, fit, _ in history)
            for (i, j), (target, _) in truth.items():
                assert component_distances(inferred.edges, i)[j] == target
                total["exact_growth_distances"] += 1
    return total


if __name__ == "__main__":
    counts = (assert_quadratic_and_fit() + assert_tolerance() +
              assert_sparse_span() + assert_growth())
    print(json.dumps(dict(sorted(counts.items())), indent=2))
