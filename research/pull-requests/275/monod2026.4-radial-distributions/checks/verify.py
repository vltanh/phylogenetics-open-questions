#!/usr/bin/env python3
"""Independent finite/exact geometry checks and numerical sampler checks. No Lean.

Polygon volumes use Fraction intersections of tropical ball inequalities;
they do not use either asserted ball-volume formula in their computation.
"""
from fractions import Fraction as F
from functools import cmp_to_key
from itertools import combinations, product
from pathlib import Path
import importlib.util
import json
import math
import random
import statistics
import time

ROOT = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location("radial_trees", ROOT / "code/radial_trees.py")
sampler = importlib.util.module_from_spec(spec)
spec.loader.exec_module(sampler)


def histories(n):
    pairs = list(combinations(range(n), 2))
    index = {pair: k for k, pair in enumerate(pairs)}

    def walk(clusters, values, step):
        if len(clusters) == 1:
            yield tuple(values)
            return
        for i, j in combinations(range(len(clusters)), 2):
            a, b = clusters[i], clusters[j]
            updated = values.copy()
            for x in a:
                for y in b:
                    updated[index[tuple(sorted((x, y)))]] = step
            remaining = [c for k, c in enumerate(clusters) if k not in (i, j)]
            yield from walk(remaining + [a + b], updated, step + 1)
    yield from walk([(i,) for i in range(n)], [None] * len(pairs), 0)


def exact_det(matrix):
    n = len(matrix)
    a = [[F(x) for x in row] for row in matrix]
    ans = F(1)
    for k in range(n):
        pivot = next((i for i in range(k, n) if a[i][k]), None)
        if pivot is None:
            return F(0)
        if pivot != k:
            a[k], a[pivot] = a[pivot], a[k]
            ans = -ans
        v = a[k][k]
        ans *= v
        for j in range(k, n):
            a[k][j] /= v
        for i in range(k + 1, n):
            scale = a[i][k]
            for j in range(k, n):
                a[i][j] -= scale * a[k][j]
    return ans


def chart_inequalities(pattern, center, radius, d):
    # h_0=0; x coordinates h_1,...,h_d. All A*x<=b.
    unit = lambda k: tuple(F(int(j + 1 == k)) for j in range(d))
    rows = []
    for k in range(d):
        a, b = unit(k), unit(k + 1)
        rows.append((tuple(a[j] - b[j] for j in range(d)), F(0)))
    for e, f in product(range(len(pattern)), repeat=2):
        a, b = unit(pattern[e]), unit(pattern[f])
        rows.append((tuple(b[j] - a[j] for j in range(d)),
                     F(radius) - center[e] + center[f]))
    return list(set(rows))


def exact_chart_volume(pattern, center, radius, d):
    rows = chart_inequalities(pattern, center, radius, d)
    if d == 1:
        lo, hi = None, None
        for (a,), b in rows:
            if a == 0:
                if b < 0:
                    return F(0)
            elif a > 0:
                hi = b / a if hi is None else min(hi, b / a)
            else:
                lo = b / a if lo is None else max(lo, b / a)
        assert lo is not None and hi is not None
        return max(F(0), hi - lo)
    assert d == 2
    vertices = set()
    for (a, b), (c, z) in combinations(rows, 2):
        determinant = a[0] * c[1] - a[1] * c[0]
        if determinant == 0:
            continue
        x = (b * c[1] - a[1] * z) / determinant
        y = (a[0] * z - b * c[0]) / determinant
        if all(v[0] * x + v[1] * y <= bound for v, bound in rows):
            vertices.add((x, y))
    if len(vertices) < 3:
        return F(0)
    cx = sum(v[0] for v in vertices) / len(vertices)
    cy = sum(v[1] for v in vertices) / len(vertices)
    def angle_compare(a, b):
        ax, ay = a[0] - cx, a[1] - cy
        bx, by = b[0] - cx, b[1] - cy
        ah = int(not (ay > 0 or (ay == 0 and ax >= 0)))
        bh = int(not (by > 0 or (by == 0 and bx >= 0)))
        if ah != bh:
            return -1 if ah < bh else 1
        cross = ax * by - ay * bx
        return -1 if cross > 0 else (1 if cross < 0 else 0)
    ordered = sorted(vertices, key=cmp_to_key(angle_compare))
    area2 = sum(a[0] * b[1] - a[1] * b[0]
                for a, b in zip(ordered, ordered[1:] + ordered[:1]))
    return abs(area2) / 2


def main():
    from scipy.integrate import quad
    from scipy.spatial import ConvexHull
    import numpy as np
    started = time.time()
    all_patterns = {}
    history_checks = 0
    for n in range(3, 7):
        patterns = list(histories(n))
        assert len(patterns) == sampler.history_count(n)
        assert len(set(patterns)) == len(patterns)
        pairs = list(combinations(range(n), 2))
        idx = {e: k for k, e in enumerate(pairs)}
        for pat in patterns:
            assert set(pat) == set(range(n - 1))
            for a, b, c in combinations(range(n), 3):
                triple = sorted(pat[idx[e]] for e in [(a, b), (a, c), (b, c)])
                assert triple[-1] == triple[-2]
            history_checks += 1
        all_patterns[n] = patterns
    cube_checks = 0
    for d in range(1, 7):
        vertices = set()
        for anchor in [None] + list(range(d)):
            def rebase(v):
                if anchor is None:
                    return tuple(v)
                return tuple(-v[anchor] if j == anchor else v[j] - v[anchor] for j in range(d))
            matrix = [[rebase([int(k == j) for k in range(d)])[i] for j in range(d)]
                      for i in range(d)]
            assert abs(exact_det(matrix)) == 1
            for vertex in product([F(0), F(1)], repeat=d):
                v = rebase(vertex)
                assert rebase(v) == vertex
                assert max((F(0),) + v) - min((F(0),) + v) <= 1
                vertices.add(v)
                cube_checks += 1
        if d == 1:
            volume = float(max(v[0] for v in vertices) - min(v[0] for v in vertices))
        else:
            volume = ConvexHull(np.array([list(map(float, v)) for v in vertices])).volume
        assert math.isclose(volume, d + 1, rel_tol=3e-10)
    ball_checks = []
    for n in [3, 4]:
        d = n - 2
        patterns = all_patterns[n]
        origin = [F(0)] * math.comb(n, 2)
        for radius in [F(1, 2), F(1), F(3)]:
            v = sum(exact_chart_volume(pat, origin, radius, d) for pat in patterns)
            assert v == F(len(patterns), math.factorial(d)) * radius ** d
            ball_checks.append({"n": n, "center": "star", "radius": str(radius), "volume": str(v)})
        base = patterns[0]
        levels = [F(0), F(3)] if n == 3 else [F(0), F(3), F(7)]
        center = [levels[k] for k in base]
        for radius in [F(1, 2), F(1), F(5, 2)]:
            v = sum(exact_chart_volume(pat, center, radius, d) for pat in patterns)
            assert v == (d + 1) * radius ** d
            ball_checks.append({"n": n, "center": "resolved", "radius": str(radius), "volume": str(v)})
        if n == 3:
            for radius in [F(4), F(10)]:
                v = sum(exact_chart_volume(pat, center, radius, d) for pat in patterns)
                assert v == 2 * radius + max(radius - 3, 0)
    tripod_checks = []
    for sigma in [0.3, 1.0, 2.0]:
        for t in [0.0, 0.2, 1.0, 4.0]:
            z = quad(lambda s: math.exp(-abs(s - t) / sigma), 0, math.inf, epsabs=1e-10)[0]
            z += 2 * quad(lambda s: math.exp(-(s + t) / sigma), 0, math.inf, epsabs=1e-10)[0]
            formula = sigma * (2 + math.exp(-t / sigma))
            assert math.isclose(z, formula, rel_tol=2e-8, abs_tol=2e-8)
            tripod_checks.append({"sigma": sigma, "t": t, "numeric": z, "formula": formula})
    rng = random.Random(20261130)
    sampler_checks = []
    for n, p in [(3, 0.5), (4, 1.0), (6, 2.0), (10, 3.0)]:
        q = []
        for _ in range(5000):
            sample = sampler.sample_tree(n, p, 1.3, rng)
            q.append(sample["q"])
            matrix = sample["distances"]
            if len(q) <= 40:
                for a, b, c in combinations(range(n), 3):
                    triple = sorted([matrix[a][b], matrix[a][c], matrix[b][c]])
                    assert triple[-1] == triple[-2]
                values = [matrix[a][b] for a, b in combinations(range(n), 2)]
                assert math.isclose(max(values) - min(values), sample["radius"], rel_tol=1e-12)
        shape = (n - 2) / p
        mean = statistics.mean(q)
        assert abs(mean - shape) <= 6 * math.sqrt(shape / len(q))
        sampler_checks.append({"n": n, "p": p, "draws": len(q), "q_mean": mean,
                               "expected_q_mean": shape})
    result = {"history_checks": history_checks, "history_counts": {n: len(p) for n, p in all_patterns.items()},
              "cube_vertex_checks": cube_checks, "exact_ball_checks": ball_checks,
              "tripod_quadrature": tripod_checks, "sampler_checks": sampler_checks,
              "normalizer_ratios_n3_to_n10": {n: str(F(math.factorial(n), 2 ** (n - 1))) for n in range(3, 11)},
              "lean_compiled": False, "checks_are_not_a_proof": True,
              "elapsed_seconds": round(time.time() - started, 3)}
    (ROOT / "checks/results.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
