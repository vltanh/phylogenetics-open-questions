#!/usr/bin/env python3
"""Independent samples from the star-centered lattice-height radial tree family.

The algorithm is exact given ideal Gamma/uniform primitives. This implementation
uses Python's floating-point random primitives; it is not an exact-real sampler.
Only off-diagonal entries represent the projective ultrametric coordinates.
"""
from __future__ import annotations
import argparse
import json
import math
import random


def history_count(n: int) -> int:
    if n < 2:
        raise ValueError("At least two leaves are required.")
    return math.factorial(n) * math.factorial(n - 1) // 2 ** (n - 1)


def log_normalizer(n: int, p: float, sigma: float) -> float:
    if n < 3 or not p > 0 or not sigma > 0:
        raise ValueError("Require n >= 3, p > 0, sigma > 0.")
    d = n - 2
    return (math.log(history_count(n)) + d * math.log(sigma)
            + math.lgamma(1 + d / p) - math.lgamma(d + 1))


def tropical_distance(a: list[list[float]], b: list[list[float]]) -> float:
    if len(a) != len(b) or len(a) < 2:
        raise ValueError("Matrices must have the same size, at least two.")
    errors = [a[i][j] - b[i][j] for i in range(len(a)) for j in range(i + 1, len(a))]
    return max(errors) - min(errors)


def sample_tree(n: int, p: float = 1.0, sigma: float = 1.0,
                rng: random.Random | None = None, positive_shift: float = 1.0) -> dict:
    log_z = log_normalizer(n, p, sigma)
    if positive_shift < 0:
        raise ValueError("The optional ordinary-distance shift must be nonnegative.")
    rng = rng or random.Random()
    d = n - 2
    if p == 1.0:
        gaps = [rng.expovariate(1.0 / sigma) for _ in range(d)]
        radius = sum(gaps)
        q = radius / sigma
    else:
        q = rng.gammavariate(d / p, 1.0)
        radius = sigma * q ** (1.0 / p)
        exponentials = [rng.expovariate(1.0) for _ in range(d)]
        total = sum(exponentials)
        gaps = [radius * z / total for z in exponentials]
    levels = [0.0]
    for gap in gaps:
        levels.append(levels[-1] + gap)
    clusters = [tuple([i]) for i in range(n)]
    matrix = [[0.0] * n for _ in range(n)]
    history = []
    for step, level in enumerate(levels):
        i, j = sorted(rng.sample(range(len(clusters)), 2))
        left, right = clusters[i], clusters[j]
        for a in left:
            for b in right:
                matrix[a][b] = matrix[b][a] = level + positive_shift
        history.append({"left": left, "right": right, "rank": step,
                        "pair_level": level + positive_shift})
        clusters.pop(j)
        clusters.pop(i)
        clusters.append(tuple(sorted(left + right)))
    return {"n": n, "p": p, "sigma": sigma, "radius": radius, "q": q,
            "gaps": gaps, "history": history, "distances": matrix,
            "positive_shift": positive_shift, "log_normalizer": log_z,
            "log_density": -q - log_z,
            "reference_measure": "equal ranked-cone lattice-height Lebesgue"}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--leaves", type=int, default=6)
    parser.add_argument("--p", type=float, default=2.0)
    parser.add_argument("--sigma", type=float, default=1.0)
    parser.add_argument("--samples", type=int, default=1)
    parser.add_argument("--seed", type=int, default=20261130)
    args = parser.parse_args()
    rng = random.Random(args.seed)
    print(json.dumps([sample_tree(args.leaves, args.p, args.sigma, rng)
                      for _ in range(args.samples)], indent=2))


if __name__ == "__main__":
    main()
