#!/usr/bin/env python3
"""Independent full 4x4 spectral oracle; no Lean compilation.

NumPy is used only for validation. The shipped executable is standard-library Python.
The oracle builds the original TK4 generator, diagonalizes its 4x4 reversible
similarity transform, and applies the Gamma Laplace transform. It obtains each
quotient mismatch by enumerating all 16 joint states, independently of the
executable's inversion and 2x2 forward formulas.
"""
from __future__ import annotations

import json
import math
from pathlib import Path
import random
import sys

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
from tk4_gamma import ModelError, fit_known_shape, fit_unknown_shape, forward_summary, reconstruct


def oracle(omega, x, y, z, alpha):
    v, u = 1 - omega, x + y
    g = omega / v
    q = np.array([[-u-z, z, x, y], [z, -u-z, y, x],
                  [g*x, g*y, -g*u-z, z], [g*y, g*x, z, -g*u-z]])
    pi = np.array([omega/2, omega/2, v/2, v/2])
    root = np.sqrt(pi)
    h = -(root[:, None] * q / root[None, :])
    assert np.max(abs(h - h.T)) < 2e-14
    values, vectors = np.linalg.eigh(h)
    assert min(values) > -1e-12
    values = np.maximum(values, 0)
    mixed = (vectors * np.exp(-alpha * np.log1p(values / alpha))) @ vectors.T
    joint = root[:, None] * mixed * root[None, :]
    stats = []
    for i, j in ((0, 2), (0, 3), (0, 1), (2, 3)):
        labels = list(range(4))
        labels[j] = labels[i]
        stats.append(sum(joint[a, b] for a in range(4) for b in range(4) if labels[a] != labels[b]))
    return joint, stats


def must_reject(fn, phrase):
    try:
        fn()
    except ModelError as exc:
        assert phrase in str(exc), (phrase, str(exc))
        return
    raise AssertionError(f"expected rejection containing {phrase!r}")


def main():
    rng = random.Random(20261129)
    cases = [(0.3, .12, .27, .19, .8), (0.7, .2, .2, .1, 2),
             (0.3, .2, .3, 0, 1.5), (0.7, 0, .3, .2, .7),
             (0.4999, .12, .27, .19, 1.4)]
    for _ in range(150):
        omega = rng.uniform(.12, .88)
        if abs(omega-.5) < .025:
            omega += .04
        x, y, z = [rng.uniform(.025, .65) for _ in range(3)]
        alpha = math.exp(rng.uniform(math.log(.3), math.log(8)))
        cases.append((omega, x, y, z, alpha))
    worst_shape = worst_distance = worst_joint = 0.0
    for omega, x, y, z, alpha in cases:
        full_joint, summaries = oracle(omega, x, y, z, alpha)
        obs = reconstruct(omega, summaries)
        worst_joint = max(worst_joint, float(np.max(abs(full_joint - np.array(obs.joint)))))
        assert np.allclose(full_joint, obs.joint, atol=3e-14, rtol=0)
        assert np.allclose(summaries, forward_summary(omega, x, y, z, alpha), atol=3e-14, rtol=0)
        known = fit_known_shape(obs, alpha)
        unknown = fit_unknown_shape(obs)
        expected_distance = 2 * omega * (x+y) + z
        assert abs(known['distance'] - expected_distance) < 2e-11
        shape_error = abs(unknown['alpha'] / alpha - 1)
        distance_error = abs(unknown['distance'] / expected_distance - 1)
        worst_shape, worst_distance = max(worst_shape, shape_error), max(worst_distance, distance_error)
        assert shape_error < 2e-7, (omega, alpha, unknown)
        assert distance_error < 2e-7
        for key, expected in [('A_to_C', x), ('A_to_G', y), ('complementary', z)]:
            assert abs(unknown['scaled_rates'][key] - expected) < 2e-7

    # Exact mathematical witness; the oracle confirms its floating-point image.
    j1, s1 = oracle(.5, .75, .75, .75, 1)
    j2, s2 = oracle(.5, .5, .5, .5, 2)
    expected = np.full((4, 4), 3/64)
    np.fill_diagonal(expected, 7/64)
    assert np.allclose(j1, expected, atol=3e-15, rtol=0)
    assert np.allclose(j2, expected, atol=3e-15, rtol=0)
    assert np.allclose(s1, [15/32]*4, atol=3e-15, rtol=0)
    balanced = reconstruct(.5, [15/32]*4)
    assert abs(fit_known_shape(balanced, 1)['distance'] - 9/4) < 1e-14
    assert abs(fit_known_shape(balanced, 2)['distance'] - 3/2) < 1e-14
    must_reject(lambda: fit_unknown_shape(balanced), 'balanced composition')

    # A valid probability matrix can invert to a negative cross rate.
    # Solving only the scalar common-rate equation would falsely accept this.
    fake_joint, fake_summary = oracle(.3, -.01, .4, .4, 1)
    assert np.min(fake_joint) > 0
    fake = reconstruct(.3, fake_summary)
    must_reject(lambda: fit_known_shape(fake, 1), 'negative off-diagonal')
    must_reject(lambda: fit_unknown_shape(fake), 'negative off-diagonal')

    must_reject(lambda: reconstruct(.3, [0, 0, 1, 0]), 'negative joint')
    must_reject(lambda: reconstruct(.5, [.7]*4), 'eigenvalues')
    must_reject(lambda: reconstruct(1, [.2]*4), 'composition')
    good = reconstruct(.3, oracle(.3, .12, .27, .19, .8)[1])
    must_reject(lambda: fit_known_shape(good, 2), 'complementary rates differ')

    report = {"status": "passed", "full_matrix_roundtrips": len(cases),
              "balanced_witness": "alpha=1,d=9/4 and alpha=2,d=3/2, summaries all 15/32",
              "invalid_model_checks": 7,
              "max_relative_shape_error": worst_shape,
              "max_relative_distance_error": worst_distance,
              "max_joint_reconstruction_error": worst_joint,
              "formal_proof": "source-reviewed draft; Lean not compiled"}
    (ROOT / 'checks' / 'population_results.json').write_text(json.dumps(report, indent=2) + '\n')
    print(json.dumps(report, indent=2))


if __name__ == '__main__':
    main()
