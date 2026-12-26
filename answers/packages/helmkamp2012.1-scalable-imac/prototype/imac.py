#!/usr/bin/env python3
"""Approximate the iMAC bias without enumerating genealogies.

Standard-library prototype. The probability bounds are for independent ideal
Kingman draws; this Python program does not certify floating-point rounding or
its pseudorandom-number generator. See README and the paper for scope.
"""
from __future__ import annotations
import argparse
import json
import math
import random
import statistics
from typing import Iterable

Mass = tuple[int, int]


def merge_random(masses: list[Mass], rng: random.Random) -> int:
    """Uniform unordered pair, O(1) array updates; return newly united AB pairs."""
    k = len(masses)
    i = rng.randrange(k)
    j = rng.randrange(k - 1)
    if j >= i:
        j += 1
    a, b = masses[i]
    c, d = masses[j]
    masses[i] = (a + c, b + d)
    # Removing j preserves the updated i even when i is the last entry.
    masses[j] = masses[-1]
    masses.pop()
    return a * d + c * b


def branch(masses: list[Mass], tau: float, rng: random.Random) -> int:
    t = 0.0
    events = 0
    while len(masses) > 1:
        k = len(masses)
        t += rng.expovariate(k * (k - 1) / 2)
        if t >= tau:
            break
        merge_random(masses, rng)
        events += 1
    return events


def locus_excess(n: int, m: int, tau: float, rng: random.Random) -> tuple[float, int]:
    """Mean cross-pair coalescence time minus tau, with the exact event model."""
    if n < 1 or m < 1 or tau < 0 or not math.isfinite(tau):
        raise ValueError("n,m must be positive and tau must be finite and nonnegative")
    a, b = [(1, 0)] * n, [(0, 1)] * m
    events = branch(a, tau, rng) + branch(b, tau, rng)
    masses = a + b
    remaining = n * m
    reward = 0.0
    while len(masses) > 1:
        k = len(masses)
        dt = rng.expovariate(k * (k - 1) / 2)
        reward += remaining * dt
        remaining -= merge_random(masses, rng)
        events += 1
    assert remaining == 0 and events == n + m - 1
    return reward / (n * m), events


def replicate(design: list[tuple[int, int]], tau: float,
              rng: random.Random) -> tuple[float, int]:
    vals = [locus_excess(n, m, tau, rng) for n, m in design]
    return min(x for x, _ in vals), sum(k for _, k in vals)


def bias(design: list[tuple[int, int]], tau: float, epsilon: float,
         delta: float, rng: random.Random) -> dict:
    if not design or any(n < 1 or m < 1 for n, m in design):
        raise ValueError("the design needs at least one locus, with positive allele counts")
    if not (math.isfinite(epsilon) and epsilon > 0 and math.isfinite(delta) and 0 < delta < 1):
        raise ValueError("epsilon > 0 and 0 < delta < 1 are required")
    # r*epsilon^2 >= 16; 2^(-q-1) <= delta.
    squared_epsilon = epsilon * epsilon
    if squared_epsilon == 0:
        raise ValueError("epsilon is too small for the floating-point sample-budget calculation")
    budget = 16 / squared_epsilon
    if not math.isfinite(budget):
        raise ValueError("the requested sample budget is not representable")
    block_size = max(1, math.ceil(budget))
    q = max(0, math.ceil(-math.log2(delta)) - 1)
    blocks = 2 * q + 1
    means = []
    events = 0
    for _ in range(blocks):
        total = 0.0
        for _ in range(block_size):
            z, count = replicate(design, tau, rng)
            total += z
            events += count
        means.append(total / block_size)
    estimate = min(1.0, max(0.0, statistics.median(means)))
    return {"tau": tau, "bias_estimate": estimate,
            "bias_interval": [max(0.0, estimate - epsilon), min(1.0, estimate + epsilon)],
            "epsilon": epsilon, "failure_bound": 2.0 ** (-q - 1),
            "blocks": blocks, "block_size": block_size,
            "replicates": blocks * block_size, "merge_events": events}


def inverse_cover(design: list[tuple[int, int]], observed: float,
                  cells: int, epsilon: float, delta: float,
                  rng: random.Random) -> dict:
    if observed < 0 or not math.isfinite(observed) or cells < 1:
        raise ValueError("observed must be finite/nonnegative and cells positive")
    lo, hi = max(0.0, observed - 1), observed
    rate_bound = sum(n * (n - 1) // 2 + m * (m - 1) // 2 for n, m in design)
    lipschitz = 1 + rate_bound
    width = (hi - lo) / cells
    kept = []
    evaluations = []
    for i in range(cells):
        left, right = lo + i * width, lo + (i + 1) * width
        tau = (left + right) / 2
        evaluation = bias(design, tau, epsilon, delta / cells, rng)
        residual = abs(tau + evaluation["bias_estimate"] - observed)
        keep = residual <= epsilon + lipschitz * width / 2
        evaluation.update(residual=residual, retained=keep)
        evaluations.append(evaluation)
        if keep:
            kept.append([left, right])
    return {"observed": observed, "root_search_interval": [lo, hi],
            "lipschitz_bound": lipschitz, "failure_bound": delta,
            "retained_cells": kept, "evaluations": evaluations,
            "interpretation": "A cover of all nonnegative roots of tau+b(tau)=observed; no uniqueness claim."}


def parse_design(text: str) -> list[tuple[int, int]]:
    result = []
    for item in text.split(","):
        n, m = item.lower().split("x")
        result.append((int(n), int(m)))
    return result


def main() -> None:
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("mode", choices=["bias", "inverse"])
    p.add_argument("--design", required=True, help="comma-separated nAxnB, e.g. 8x12,8x12,4x9")
    p.add_argument("--tau", type=float, default=0.0)
    p.add_argument("--observed", type=float, default=1.0)
    p.add_argument("--cells", type=int, default=11)
    p.add_argument("--epsilon", type=float, default=0.2)
    p.add_argument("--delta", type=float, default=0.05)
    p.add_argument("--seed", type=int, default=1729)
    args = p.parse_args()
    design, rng = parse_design(args.design), random.Random(args.seed)
    if args.mode == "bias":
        result = bias(design, args.tau, args.epsilon, args.delta, rng)
    else:
        result = inverse_cover(design, args.observed, args.cells,
                               args.epsilon, args.delta, rng)
    result["model_note"] = "Ideal-draw probability guarantee; floating-point and PRNG errors are not certified."
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
