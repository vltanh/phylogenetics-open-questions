"""Exact shared-path check and seeded comparisons for the Add subscore."""
from fractions import Fraction
from itertools import combinations, product
import json
from math import prod
from operator import xor
from functools import reduce
from pathlib import Path

import numpy as np

from calibrate import fit_pair, nonadditive_covariance, standardized_spectrum


def exact_overlap_checks():
    fidelities = [Fraction(3, 4), Fraction(1, 2), Fraction(2, 3),
                  Fraction(5, 6), Fraction(7, 9)]
    edges = [(0, "P"), (1, "P"), ("P", "R"), ("R", 2), ("R", 3)]
    neighbors = {v: [] for edge in edges for v in edge}
    for e, (u, v) in enumerate(edges):
        neighbors[u].append((v, e))
        neighbors[v].append((u, e))

    def path_from(u, parent):
        yield u, frozenset()
        for v, e in neighbors[u]:
            if v != parent:
                for w, path in path_from(v, u):
                    yield w, path | {e}

    paths = [dict(path_from(i, None))[j] for i, j in combinations(range(4), 2)]
    both = [[Fraction(0)] * len(paths) for _ in paths]
    marginal = [Fraction(0)] * len(paths)
    for flips in product(range(4), repeat=len(edges)):
        mass = prod((1 + 3 * theta) / 4 if value == 0 else (1 - theta) / 4
                    for theta, value in zip(fidelities, flips, strict=True))
        mismatch = [bool(reduce(xor, (flips[e] for e in path), 0)) for path in paths]
        for a, m in enumerate(mismatch):
            if m:
                marginal[a] += mass
                for b, k in enumerate(mismatch):
                    if k:
                        both[a][b] += mass
    for a, p in enumerate(paths):
        for b, q in enumerate(paths):
            phi = prod(fidelities[e] for e in p & q)
            scale = prod(fidelities[e] for e in p) * prod(fidelities[e] for e in q)
            actual = (both[a][b] - marginal[a] * marginal[b]) / scale
            expected = Fraction(3, 16) * (1 / phi**2 + 2 / phi - 3)
            assert actual == expected
    return len(paths) ** 2


def model(stem, singleton, cluster_stem, nested, pendant):
    # All parameters are positive. P is the attachment for the specified cherry.
    return [(6, 0, 0.08), (6, 1, 0.12), (6, 7, stem),
            (7, 2, singleton), (7, 8, cluster_stem),
            (8, 3, pendant), (8, 9, nested),
            (9, 4, pendant), (9, 5, pendant)]


def model_spectrum(edges):
    depths = {6: 0.0}
    ancestors = {6: {6}}
    for parent, child, length in edges:
        depths[child] = depths[parent] + length
        ancestors[child] = ancestors[parent] | {child}
    overlap = np.array([[max(depths[a] for a in ancestors[i] & ancestors[j])
                         for j in range(2, 6)] for i in range(2, 6)])
    a, b = depths[0], depths[1]
    residual = nonadditive_covariance(a, b, overlap)
    return standardized_spectrum(residual, residual.diagonal())


def simulate_alignment(edges, sites, rng):
    states = {6: rng.integers(0, 4, size=sites, dtype=np.int8)}
    for parent, child, length in edges:
        theta = np.exp(-4 * length / 3)
        refresh = rng.integers(0, 4, size=sites, dtype=np.int8)
        states[child] = np.where(rng.random(sites) < theta, states[parent], refresh)
    return np.vstack([states[i] for i in range(6)])


def run_checks():
    result = {"exact_path_covariances": exact_overlap_checks()}
    cases = {"near_star": model(1e-5, 0.2, 1e-5, 1e-5, 0.2),
             "cluster": model(1e-6, 0.004, 0.3, 1e-6, 1e-6),
             "moderate": model(0.025, 0.04, 0.3, 0.035, 0.05)}
    epsilons = [0.02, 0.002, 0.0002]
    extremes = [float(model_spectrum(model(e**3, e, 0.3, e**3, e**3))[-1]) for e in epsilons]
    assert extremes[0] < extremes[1] < extremes[2] < 3
    assert extremes[-1] > 2.99
    result["sharpness_lambdas"] = [round(x, 8) for x in extremes]

    rng = np.random.default_rng(163402)
    squared = rng.normal(size=(200_000, 3)) ** 2
    # 95th percentile for chi-square with three degrees of freedom.
    cutoff = 7.814727903251179
    result["computed_nulls"] = {}
    for name, edges in cases.items():
        eig = model_spectrum(edges)
        largest = float(eig[-1])
        assert 0 < largest <= 3
        gamma = min(1, 1 / largest)
        q = squared @ eig
        tail = [float(np.mean(g * q > cutoff)) for g in (1 / 3, gamma, 1)]
        assert tail[0] <= tail[1] <= 0.052
        result["computed_nulls"][name] = {
            "spectrum": [round(float(x), 8) for x in eig],
            "gamma": round(gamma, 8),
            "rejection_default_calibrated_unscaled": tail,
        }
    assert result["computed_nulls"]["near_star"]["rejection_default_calibrated_unscaled"][1] > 0.047
    assert result["computed_nulls"]["cluster"]["rejection_default_calibrated_unscaled"][2] > 0.09

    edges = cases["moderate"]
    alignment = simulate_alignment(edges, 80_000, rng)
    fitted = fit_pair(alignment, 0, 1)
    assert abs(fitted.lambda_max - model_spectrum(edges)[-1]) < 0.06
    swapped = fit_pair(alignment, 1, 0)
    assert np.allclose(fitted.spectrum, swapped.spectrum)
    assert np.isclose(fitted.add, swapped.add)
    result["alignment_fit_largest_eigenvalue"] = round(fitted.lambda_max, 8)
    return result


if __name__ == "__main__":
    results = run_checks()
    print(json.dumps(results, indent=2))
    expected = Path(__file__).with_name("results.json")
    assert results == json.loads(expected.read_text())
