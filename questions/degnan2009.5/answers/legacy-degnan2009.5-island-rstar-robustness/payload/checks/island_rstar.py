#!/usr/bin/env python3
"""Evaluate the sharp conditional-occupancy R* robustness region.

This is a floating-point companion, not extracted or formally verified code.
The optional three probabilities are an ideal topology law, not raw counts.
"""

from __future__ import annotations

import argparse
import json
import math


def coefficients(demes: int, epochs: list[tuple[float, float, float]]):
    if demes < 2:
        raise ValueError("At least two demes are required.")
    ans = []
    for c, m, duration in epochs:
        if min(c, m, duration) < 0 or not all(map(math.isfinite, (c, m, duration))):
            raise ValueError("Rates and durations must be finite and nonnegative.")
        rate = c + 2 * demes * m
        e = math.exp(-rate * duration)
        r = c / rate if rate else 0.0
        ans.append((e, r))
    return ans


def bias(epochs):
    total, prefix = 0.0, 1.0
    for e, r in epochs:
        total += prefix * r * (1 - e)
        prefix *= e
    return total


def analyze(demes, survival, epochs, probabilities=None):
    if not math.isfinite(survival) or not 0 <= survival <= 1:
        raise ValueError("Survival must lie in [0,1].")
    coeff = coefficients(demes, epochs)
    b = bias(coeff)
    floor = survival * (1 - b) / 3
    result = {
        "demes": demes,
        "survival": survival,
        "bias": b,
        "sharp_worst_margin": 1 - survival * (1 + b),
        "uniformly_strict_Rstar": survival * (1 + b) < 1,
        "pairwise_model_images_overlap": survival * (1 + b) >= 1,
        "all_three_model_images_overlap": survival * (2 + b) >= 2,
        "best_epoch_order": sorted(range(len(coeff)), key=lambda i: coeff[i][1]),
        "worst_epoch_order": sorted(range(len(coeff)), key=lambda i: -coeff[i][1]),
        "minimum_bias_over_epoch_orders": bias(sorted(coeff, key=lambda x: x[1])),
        "maximum_bias_over_epoch_orders": bias(sorted(coeff, key=lambda x: -x[1])),
    }
    if probabilities is not None:
        if min(probabilities) < 0 or not math.isclose(sum(probabilities), 1, abs_tol=1e-10):
            raise ValueError("Probabilities must be nonnegative and sum to one.")
        # The triangle's coordinate inequalities also cover s*b = 0.
        result["feasible_truths_at_supplied_law"] = [
            i for i in range(3)
            if all(probabilities[j] + 1e-12 >= floor + (1 - survival if i == j else 0)
                   for j in range(3))
        ]
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--demes", type=int, required=True)
    parser.add_argument("--survival", type=float, required=True)
    parser.add_argument("--epoch", type=float, nargs=3, action="append", default=[],
                        metavar=("COALESCENCE", "MIGRATION", "DURATION"))
    parser.add_argument("--probabilities", type=float, nargs=3)
    args = parser.parse_args()
    try:
        result = analyze(args.demes, args.survival, args.epoch, args.probabilities)
    except ValueError as exc:
        parser.error(str(exc))
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
