#!/usr/bin/env python3
"""Evaluate weighted maxZ variances for a supplied reversible tree model.

Usage: python checks/weighted_maxz.py checks/example.json
Requires NumPy. Floating-point reference implementation; reports no p-values.
"""
import argparse
import json
import math

import numpy as np


def leaves(tree):
    pending = [tree]
    while pending:
        node = pending.pop()
        if "state" in node:
            yield node
        else:
            pending.extend((node["right"], node["left"]))


def attenuation(tree, rate, weight_scale):
    """Return root attenuation and the full quadratic leaf-pair sum."""
    pending = [(tree, False)]
    values = {}
    while pending:
        node, ready = pending.pop()
        if "state" in node:
            w = float(node["weight"]) / weight_scale
            values[id(node)] = (w, w * w)
        elif ready:
            a, b = float(node["left_length"]), float(node["right_length"])
            if min(a, b) < 0 or not all(map(math.isfinite, (a, b))):
                raise ValueError("edge lengths must be finite and nonnegative")
            al, vl = values.pop(id(node["left"]))
            ar, vr = values.pop(id(node["right"]))
            u, v = math.exp(-rate * a) * al, math.exp(-rate * b) * ar
            values[id(node)] = (u + v, vl + vr + 2 * u * v)
        else:
            pending.extend(((node, True), (node["right"], False), (node["left"], False)))
    return values[id(tree)]


def score(spec):
    pi = np.asarray(spec["stationary"], dtype=float)
    q = np.asarray(spec["generator"], dtype=float)
    rows = np.asarray(spec["score_rows"], dtype=float)
    n = len(pi)
    if n < 2 or q.shape != (n, n) or rows.ndim != 2 or rows.shape[1] != n:
        raise ValueError("stationary, generator, and score_rows dimensions disagree")
    if not all(np.all(np.isfinite(x)) for x in (pi, q, rows)):
        raise ValueError("all numerical inputs must be finite")
    if np.min(pi) <= 0 or not np.isclose(pi.sum(), 1.0, atol=1e-10):
        raise ValueError("stationary probabilities must be positive and sum to one")
    offdiag = q.copy()
    np.fill_diagonal(offdiag, 0)
    if np.min(offdiag) < -1e-12 or not np.allclose(q.sum(axis=1), 0, atol=1e-10):
        raise ValueError("generator must have nonnegative off-diagonals and zero row sums")
    if not np.allclose(pi @ q, 0, atol=1e-10):
        raise ValueError("stationary probabilities do not annihilate generator")
    root_pi = np.sqrt(pi)
    symmetric = -root_pi[:, None] * q / root_pi[None, :]
    if not np.allclose(symmetric, symmetric.T, atol=1e-10):
        raise ValueError("generator is not reversible for the supplied stationary distribution")
    rates, eigenvectors = np.linalg.eigh((symmetric + symmetric.T) / 2)
    if abs(rates[0]) > 1e-9 or np.min(rates[1:]) <= 1e-10:
        raise ValueError("generator must be irreducible with one zero eigenvalue")
    rates = rates[1:]
    modes = (eigenvectors[:, 1:] / root_pi[:, None]).T
    tips = list(leaves(spec["tree"]))
    weights = np.array([float(x["weight"]) for x in tips])
    states = [int(x["state"]) for x in tips]
    if not len(tips) or not np.all(np.isfinite(weights)) or np.min(weights) < 0:
        raise ValueError("weights must be finite and nonnegative")
    if weights.sum() <= 0 or any(s < 0 or s >= n for s in states):
        raise ValueError("positive total weight and valid residue states are required")
    scale = float(weights.sum())
    # Separate scalar traversals use O(number of leaves + number of modes) storage.
    factors = np.array([attenuation(spec["tree"], float(rate), scale)[1] for rate in rates])
    coefficients = (rows * pi[None, :]) @ modes.T
    base_variance = np.sum(coefficients**2, axis=1)
    variance = coefficients**2 @ factors
    profile = np.bincount(states, weights=weights / scale, minlength=n)
    numerator = rows @ (profile - pi)
    nonconstant = base_variance > 1e-12
    ratios = variance[nonconstant] / base_variance[nonconstant]
    z = [float(numerator[j] / math.sqrt(variance[j])) if nonconstant[j] else None
         for j in range(len(rows))]
    return {
        "normalized_weights": (weights / scale).tolist(),
        "spectral_rates": rates.tolist(),
        "spectral_factors": factors.tolist(),
        "profile": profile.tolist(),
        "iid_row_variances": base_variance.tolist(),
        "true_row_variances": variance.tolist(),
        "row_variance_multipliers": [float(variance[j] / base_variance[j])
                                     if nonconstant[j] else None for j in range(len(rows))],
        "weighted_z_rows": z,
        "weighted_max_z": max((x for x in z if x is not None), default=None),
        "sharp_all_direction_multiplier_interval": [float(factors.min()), float(factors.max())],
        "fixed_rows_have_common_multiplier_numerically": bool(
            len(ratios) < 2 or np.allclose(ratios, ratios[0], atol=1e-10)),
        "interpretation": "Null second moments only; no p-value or alignment-accuracy claim."
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input")
    args = parser.parse_args()
    with open(args.input, encoding="utf-8") as stream:
        spec = json.load(stream)
    print(json.dumps(score(spec), indent=2))


if __name__ == "__main__":
    main()
