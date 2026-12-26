#!/usr/bin/env python3
"""Complement-clade forward map and inversion for the anchored cherry-star class.

This is a research prototype, not a Lean-extracted program. Rational forward
evaluation and residual certificates are exact; numerical least-squares output
is accompanied by its residual and has no convergence guarantee.
"""
from __future__ import annotations

import argparse
import json
from fractions import Fraction
from math import log
from typing import Sequence


def coefficients(x: Sequence):
    """Coefficients of product_i (1-x_i+x_i*z), by positive DP."""
    c = [1]
    for p in x:
        d = [0] * (len(c) + 1)
        for k, value in enumerate(c):
            d[k] += (1 - p) * value
            d[k + 1] += p * value
        c = d
    return c


def weight(k: int):
    if k < 2:
        raise ValueError("At least two root lineages are required")
    return Fraction(2, k * (k - 1))


def validate(x: Sequence, s: int):
    if not x or s < 1 or any(p < 0 or p > 1 for p in x):
        raise ValueError("Require r>=1, s>=1, and every split probability in [0,1]")


def forward(x: Sequence, s: int = 1):
    """Stable O(r^3) arithmetic; recomputes each leave-one-out polynomial."""
    validate(x, s)
    base = len(x) + s
    return [p * sum(c * weight(base + k + 1)
                    for k, c in enumerate(coefficients(x[:i] + x[i + 1:])))
            for i, p in enumerate(x)]


def anchor_probability(x: Sequence, s: int = 1):
    validate(x, s)
    base = len(x) + s
    return sum(c * weight(base + k) for k, c in enumerate(coefficients(x)))


def forward_rational_fast(x: Sequence[Fraction], s: int = 1):
    """Exact O(r^2) arithmetic via division by each known affine factor.

    The division direction uses a nonzero coefficient, including at endpoints.
    This version intentionally accepts rational inputs only: floating-point
    polynomial deflation can suffer cancellation.
    """
    validate(x, s)
    if any(not isinstance(p, Fraction) for p in x):
        raise TypeError("Use fractions.Fraction for exact polynomial division")
    r = len(x)
    c = coefficients(x)
    q = []
    for p in x:
        a = 1 - p
        d = [Fraction(0)] * r
        if a >= p:
            d[0] = c[0] / a
            for k in range(1, r):
                d[k] = (c[k] - p * d[k - 1]) / a
            assert p * d[-1] == c[-1]
        else:
            d[-1] = c[-1] / p
            for k in range(r - 1, 0, -1):
                d[k - 1] = (c[k] - a * d[k]) / p
            assert a * d[0] == c[0]
        q.append(p * sum(v * weight(r + s + k + 1) for k, v in enumerate(d)))
    return q


def recovery_constant(r: int, s: int):
    if r < 1 or s < 1:
        raise ValueError("Require r>=1 and s>=1")
    n = 2 * r + s
    return Fraction(2 * s, n * (n - 1) * (n - 2))


def residual_certificate(candidate: Sequence[Fraction], target: Sequence[Fraction], s: int = 1):
    """Exact bound on ||candidate-x_true||_1 if target=Q(x_true).

    With target observation error bounded by delta in l1, add delta/c to
    this bound. The theorem does not assert that an arbitrary target is in
    the model image.
    """
    if len(candidate) != len(target):
        raise ValueError("Candidate and target dimensions differ")
    fitted = forward_rational_fast(candidate, s)
    residual = sum(abs(a - b) for a, b in zip(fitted, target))
    return residual / recovery_constant(len(candidate), s)


def recover(target: Sequence[float], s: int = 1):
    import numpy as np
    from scipy.optimize import least_squares

    q = np.asarray(target, dtype=float)
    r = len(q)
    if r < 1 or s < 1 or np.any(~np.isfinite(q)):
        raise ValueError("Require finite observations, r>=1 and s>=1")
    # Scaling makes the optimizer's stopping tolerances less dependent on r.
    scale = float(weight(r + s + 1))
    start = np.clip(q / scale, 1e-5, 1 - 1e-5)
    def residual(x):
        return (np.asarray(forward(list(x), s), dtype=float) - q) / scale
    result = least_squares(residual, start, bounds=(0, 1),
                           xtol=1e-13, ftol=1e-13, gtol=1e-13,
                           max_nfev=5000)
    fitted = np.asarray(forward(list(result.x), s), dtype=float)
    l1_residual = float(np.abs(fitted - q).sum())
    return {
        "split_probabilities": result.x.tolist(),
        "coalescent_lengths": [-log(v) if v > 0 else None for v in result.x],
        "fitted_clade_probabilities": fitted.tolist(),
        "l1_residual": l1_residual,
        "numerical_l1_inverse_bound": l1_residual / float(recovery_constant(r, s)),
        "optimizer_success": bool(result.success),
        "optimizer_message": str(result.message),
        "note": "The inverse bound is numerical; use rational certify for exact arithmetic."
    }


def parse_rationals(text: str):
    return [Fraction(t.strip()) for t in text.split(",")]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=["forward", "recover", "certify"])
    parser.add_argument("--x", help="Comma-separated split probabilities, rational or decimal")
    parser.add_argument("--q", help="Comma-separated complement-clade probabilities")
    parser.add_argument("--s", type=int, default=1, help="Number of singleton anchors")
    args = parser.parse_args()
    if args.mode == "forward":
        x = parse_rationals(args.x)
        print(json.dumps({"q": list(map(str, forward_rational_fast(x, args.s))),
                          "anchor_q": str(anchor_probability(x, args.s)),
                          "recovery_constant": str(recovery_constant(len(x), args.s))}, indent=2))
    elif args.mode == "recover":
        print(json.dumps(recover([float(p) for p in parse_rationals(args.q)], args.s), indent=2))
    else:
        bound = residual_certificate(parse_rationals(args.x), parse_rationals(args.q), args.s)
        print(json.dumps({"exact_l1_inverse_bound": str(bound),
                          "condition": "target Q is in this model image"}, indent=2))


if __name__ == "__main__":
    main()
