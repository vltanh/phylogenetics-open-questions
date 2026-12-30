"""Check rational population tables and enumerate nonnegative fitting faces."""

from fractions import Fraction
from itertools import product
from math import log, sqrt
from pathlib import Path
import sys

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
from rate_start import DiscreteRates, corrected_distance, path_design, weighted_fit


def transform(theta):
    return (1 + theta) ** 2 / 4


def joint(theta):
    eigenvalue = transform(theta)
    return np.array([[float((1 + (3 if i == j else -1) * eigenvalue) / 16)
                      for j in range(4)] for i in range(4)])


def check_population():
    law = DiscreteRates([(1, 0), (2, 1), (1, 2)])
    pi = np.full(4, 0.25)
    for theta in (Fraction(1), Fraction(7, 8), Fraction(1, 2), Fraction(1, 80)):
        table = joint(theta)
        recovered = corrected_distance(table, pi, law, 0)
        assert recovered["accepted"]
        assert abs(recovered["distance"] + 3 * log(theta) / 4) < 6e-12

    theta = Fraction(1, 2)
    true_mismatch = Fraction(0)
    imputed_mismatch = Fraction(0)
    for weight, rate in ((Fraction(1, 4), 0), (Fraction(1, 2), 1), (Fraction(1, 4), 2)):
        probs = [(1 + 3 * theta ** rate) / 4] + [(1 - theta ** rate) / 4] * 3
        true_mismatch += weight * (1 - probs[0])
        for a, b, c in product(range(4), repeat=3):
            changes = len({a, b, c}) - 1
            imputed_mismatch += weight * probs[a] * probs[b] * probs[c] * changes / 3
    assert true_mismatch == 1 - (1 + 3 * transform(theta)) / 4
    assert 0 < imputed_mismatch < true_mismatch
    pars_eigenvalue = 1 - 4 * imputed_mismatch / 3
    imputed_theta = 2 * sqrt(pars_eigenvalue) - 1
    roots = np.array([[float((1 - imputed_mismatch) / 4 if i == j else imputed_mismatch / 12)
                       for j in range(4)] for i in range(4)])
    recovered = corrected_distance(roots, pi, law, 0)
    assert abs(recovered["distance"] + 3 * log(imputed_theta) / 4) < 1e-12
    assert recovered["distance"] < -3 * log(theta) / 4


def enumerate_faces(design, y, weights):
    matrix = design * np.sqrt(weights)[:, None]
    target = y * np.sqrt(weights)
    candidates = []
    for mask in product((False, True), repeat=design.shape[1]):
        fit = np.zeros(design.shape[1])
        selected = np.array(mask, dtype=bool)
        if selected.any():
            fit[selected] = np.linalg.lstsq(matrix[:, selected], target, rcond=None)[0]
        if min(fit) >= 0:
            candidates.append((np.sum((matrix @ fit - target) ** 2), fit))
    return min(candidates, key=lambda result: result[0])[1]


def check_fits():
    _, design, _ = path_design([("a", "u"), ("b", "u"), ("u", "v"), ("v", "c"), ("v", "d")], "abcd")
    truth = np.array([0, 0.2, 0.1, 0, 0.4])
    noise = np.array([0.05, -0.10, -0.19, 0.1, 0.15, -0.08])
    weights = np.array([2, 4, 3, 1, 5, 2])
    observed = design @ truth + noise
    for m in range(len(weights) + 1):
        keep = np.arange(len(weights)) != m
        result = weighted_fit(design[keep], observed[keep], np.abs(noise[keep]), weights[keep])
        if np.linalg.matrix_rank(design[keep]) < len(truth):
            assert result is None
            continue
        fit, radius = result
        expected = enumerate_faces(design[keep], observed[keep], weights[keep])
        assert np.allclose(fit, expected, atol=1e-13, rtol=0)
        assert np.all(np.abs(truth - fit) <= radius)


if __name__ == "__main__":
    check_population()
    check_fits()
    print("Rational population, modal parsimony and exhaustive fitting-face checks passed")
