#!/usr/bin/env python3
"""Independent exact arithmetic checks. Does not invoke or validate Lean."""
from fractions import Fraction as Q
from itertools import combinations, product
from pathlib import Path
import json
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from vertices import vertices, two_site_vertices, caterpillars, tropical_distance


def solve(rows, rhs):
    """Small exact Gaussian elimination, independent of the hinge formula."""
    n = len(rhs)
    a = [list(map(Q, row)) + [Q(b)] for row, b in zip(rows, rhs)]
    for j in range(n):
        pivot = next((i for i in range(j, n) if a[i][j]), None)
        if pivot is None:
            return None
        a[j], a[pivot] = a[pivot], a[j]
        c = a[j][j]
        a[j] = [x / c for x in a[j]]
        for i in range(n):
            if i != j:
                c = a[i][j]
                a[i] = [x - c * y for x, y in zip(a[i], a[j])]
    return tuple(a[i][-1] for i in range(n))


def basis_vertices(p, L):
    """Enumerate every full-rank active basis of the ordinary inequalities."""
    k = len(p)
    rows = []
    rhs = []
    for sign, bound in [(-1, 0), (1, L)]:
        rows.append([sign] + [0] * k)
        rhs.append(bound)
    for i, a in enumerate(p):
        for ct, ci, b in [(0, -1, 0), (0, 1, a), (-1, 1, 0), (1, -1, L - a)]:
            row = [0] * (k + 1)
            row[0], row[i + 1] = ct, ci
            rows.append(row)
            rhs.append(b)
    answer = set()
    for ix in combinations(range(len(rows)), k + 1):
        x = solve([rows[i] for i in ix], [rhs[i] for i in ix])
        if x is not None and all(sum(a * b for a, b in zip(row, x)) <= bound
                                 for row, bound in zip(rows, rhs)):
            answer.add(x)
    return answer


def hinge_vertices(p, L):
    """Declarative finite-image formula used by the Lean source."""
    p, L = tuple(map(Q, p)), Q(L)
    k = len(p)
    result = {(Q(0),) * (k + 1), (L,) + p}
    for i in range(k):
        for mask in product((False, True), repeat=k):
            t = p[i] if mask[i] else L - p[i]
            result.add((t,) + tuple(min(t, a) if bit else max(0, t - L + a)
                                    for a, bit in zip(p, mask)))
    return result


def is_ultrametric(edges, u):
    d = dict(zip(edges, u))
    n = max(max(e) for e in edges) + 1
    return all(sorted((d[i, j], d[i, k], d[j, k]))[1] ==
               sorted((d[i, j], d[i, k], d[j, k]))[2]
               for i, j, k in combinations(range(n), 3))


def main():
    checked = 0
    for k in range(4):
        for p in product(range(1, 4), repeat=k):
            stream = list(vertices(p, 4))
            assert len(stream) == len(set(stream)), (p, "duplicate")
            assert set(stream) == hinge_vertices(p, 4) == basis_vertices(p, 4), p
            separated = all(p[i] != p[j] and p[i] + p[j] != 4
                            for i, j in combinations(range(k), 2))
            assert (len(stream) == k * 2**k + 2) == separated
            checked += 1
    for k in range(1, 11):
        assert len(list(vertices([1] * k, 2))) == 2**k + 2
        assert len(list(vertices(range(1, k + 1), 2 * k + 1))) == k * 2**k + 2
    tree_checks = 0
    median_checks = 0
    for n in range(3, 21):
        edges, u, v = caterpillars(n)
        assert is_ultrametric(edges, u) and is_ultrametric(edges, v)
        delta = [b - a for a, b in zip(u, v)]
        low, high = min(delta), max(delta)
        assert delta.index(low) == edges.index((n - 2, n - 1))
        assert delta.index(high) == edges.index((0, 1))
        middle = [d - low for d in delta if low < d < high]
        assert len(set(middle)) == len(middle) == len(edges) - 2
        assert not (set(middle) & {high - low - d for d in middle})
        tree_checks += 1
        if n <= 5:
            xs = list(two_site_vertices(u, v))
            k = len(edges) - 2
            assert len(xs) == k * 2**k + 2
            for x in xs:
                assert tropical_distance(x, u) + tropical_distance(x, v) == high - low
                median_checks += 1
            # All even sample sizes 2,4,...,10: scaled outer tree intervals
            # contain the central interval; the same exact vertex set minimizes.
            for r in range(1, 6):
                sample = [tuple(j * a for a in u) for j in range(1, r + 1)]
                sample += [tuple(j * a for a in v) for j in range(1, r + 1)]
                gauges = {tuple(a - w[0] for a in w) for w in sample}
                assert len(gauges) == 2 * r
                lower = sum(tropical_distance(tuple(j * a for a in u),
                                              tuple(j * a for a in v))
                            for j in range(1, r + 1))
                assert all(sum(tropical_distance(x, w) for w in sample) == lower for x in xs)
    print(json.dumps({"independent_active_basis_cases": checked,
                      "midpoint_and_generic_counts": 20,
                      "caterpillar_sizes": tree_checks,
                      "exact_tree_vertex_metric_checks": median_checks,
                      "even_distinct_samples": 15,
                      "lean_compilation": "not run"}, indent=2))


if __name__ == "__main__":
    main()
