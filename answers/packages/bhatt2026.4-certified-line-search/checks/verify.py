#!/usr/bin/env python3
"""Exact regressions and adversarial certificate checks; no stochastic tolerances."""
from dataclasses import replace
from fractions import Fraction as F
from itertools import combinations
from random import Random
from solver import solve, verify, profile, path, vector


def ultrametric(z, n):
    pairs = list(combinations(range(n), 2))
    d = {p: v for p, v in zip(pairs, z)}
    for i, j, k in combinations(range(n), 3):
        a = sorted((d[i, j], d[i, k], d[j, k]))
        if a[1] != a[2]:
            return False
    return min(z) > 0


def random_tree(n, rng):
    clusters = [{i} for i in range(n)]
    distances = {}
    height = F(1)
    while len(clusters) > 1:
        i, j = sorted(rng.sample(range(len(clusters)), 2), reverse=True)
        a, b = clusters.pop(i), clusters.pop(j)
        for x in a:
            for y in b:
                distances[tuple(sorted((x, y)))] = height
        clusters.append(a | b)
        height += F(rng.randrange(1, 4), rng.randrange(1, 4))
    diameter = max(distances.values())
    return tuple(F(10) * distances[p] / diameter for p in combinations(range(n), 2))


def main():
    rng = Random(20261129)
    certificates = probes = tree_probes = tamper_rejections = 0
    for n in range(3, 10):
        for repetition in range(18):
            u, v = random_tree(n, rng), random_tree(n, rng)
            y = tuple(F(rng.randrange(0, 11), rng.randrange(1, 5)) for _ in u)
            w = tuple(F(rng.randrange(0, 6), rng.randrange(1, 5)) for _ in u)
            if not sum(w):
                w = (F(1),) + w[1:]
            for normalized in (False, True):
                ans = solve(u, v, y, w, normalized)
                assert verify(u, v, y, w, ans)
                certificates += 1
                lo, hi = min(b - a for a, b in zip(u, v)), max(b - a for a, b in zip(u, v))
                for j in range(19):
                    t = lo + (hi - lo) * F(j, 18)
                    z = path(u, v, t, normalized)
                    assert profile(y, w, z)[0] >= ans.loss
                    probes += 1
                    assert ultrametric(z, n)
                    tree_probes += 1
                assert ans.coordinate_updates <= 2 * len(u)
                assert len(ans.cells) <= len(u)
                forged_cases = [replace(ans, loss=ans.loss - 1),
                                replace(ans, score=ans.score + 1),
                                replace(ans, parameter=hi + 1)]
                if ans.cells:
                    forged_cases.append(replace(ans, cells=ans.cells[:-1]))
                for forged in forged_cases:
                    assert not verify(u, v, y, w, forged)
                    tamper_rejections += 1
    # Boundary/degenerate cases: same endpoints; duplicate knots; zero data;
    # single positive weight; proportional observations; single coordinate.
    for u, v, y, w in [
        ([1, 2, 2], [1, 2, 2], [2, 4, 4], [1, 1, 1]),
        ([1, 3, 3], [3, 1, 3], [0, 0, 0], [1, 1, 1]),
        ([1, 3, 3], [3, 1, 3], [2, 4, 4], [0, 0, 1]),
        ([1, 3, 3], [3, 1, 3], [2, 6, 6], [1, 1, 1]),
        ([1], [1], [2], [1]),
    ]:
        for mode in (False, True):
            ans = solve(u, v, y, w, mode)
            assert verify(u, v, y, w, ans)
            certificates += 1
    # A nonzero-loss interior optimum, missed by breakpoint-only search.
    u = vector([2, 5, 5, 5, 5, 3])
    v = vector([3, 5, 5, 5, 5, 2])
    y = vector([2, 4, 4, 4, 4, 2])
    w = vector([1] * 6)
    ans = solve(u, v, y, w)
    assert verify(u, v, y, w, ans)
    assert ans.parameter not in {F(-1), F(0), F(1)}
    assert ans.loss > 0
    assert profile(vector([1, 2, 2]), vector([1, 1, 1]), vector([2, 3, 3]))[0] == F(1, 11)
    print({"certificates": certificates + 1, "comparison_probes": probes,
           "ultrametric_checks": tree_probes, "tamper_rejections": tamper_rejections,
           "interior_parameter": str(ans.parameter), "interior_loss": str(ans.loss),
           "interior_scale": str(ans.scale)})


if __name__ == "__main__":
    main()
