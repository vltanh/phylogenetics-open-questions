#!/usr/bin/env python3
"""Exact soft/hard topology LRTs for independent trinomial observations.

Inputs are integer counts, not fractional quartet weights. All p-values use
inclusive tails and exact rational comparisons, including ties.
"""
from __future__ import annotations

import argparse
from collections import defaultdict
from fractions import Fraction as Q
from functools import lru_cache
import json
from math import comb


@lru_cache(None)
def profiles(n: int) -> tuple[Q, ...]:
    if n < 0:
        raise ValueError("sample size must be nonnegative")
    if n == 0:
        return (Q(1),)
    baseline = Q(1, 3) ** n
    return tuple(
        baseline if 3*k <= n else Q(k, n)**k * Q(n-k, 2*n)**(n-k)
        for k in range(n+1)
    )


def score(counts: tuple[int, int, int], target: int | None) -> Q:
    n = sum(counts)
    f = profiles(n)
    numerator = max(f[k] for k in counts)
    return numerator / (Q(1, 3)**n if target is None else f[counts[target]])


def states(n: int):
    for a in range(n+1):
        for b in range(n-a+1):
            c = n-a-b
            yield (a, b, c), comb(n, a)*comb(n-a, b)


def exact_pvalues(counts: tuple[int, int, int]) -> dict:
    if len(counts) != 3 or any(type(k) is not int or k < 0 for k in counts):
        raise ValueError("three nonnegative integer counts are required")
    n = sum(counts)
    observed = [score(counts, i) for i in (0, 1, 2, None)]
    numerators = [0]*4
    for x, multiplicity in states(n):
        for j, target in enumerate((0, 1, 2, None)):
            if score(x, target) >= observed[j]:
                numerators[j] += multiplicity
    pvals = [Q(a, 3**n) for a in numerators]
    return {"n": n, "counts": list(counts),
            "soft": [str(p) for p in pvals[:3]], "hard": str(pvals[3]),
            "soft_decimal": [float(p) for p in pvals[:3]],
            "hard_decimal": float(pvals[3])}


def independent_law(probabilities):
    """Independent convolution; also used as an independent verification route."""
    law = {(0, 0, 0): Q(1)}
    for p in probabilities:
        if len(p) != 3 or sum(p) != 1 or min(p) < 0:
            raise ValueError("invalid categorical probabilities")
        out = defaultdict(Q)
        for x, mass in law.items():
            for j in range(3):
                y = list(x)
                y[j] += 1
                out[tuple(y)] += mass*p[j]
        law = dict(out)
    return law


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("counts", nargs=3, type=int)
    parser.add_argument("--alpha", type=Q, default=Q(1, 20))
    args = parser.parse_args()
    if not 0 <= args.alpha <= 1:
        parser.error("alpha must lie in [0,1]")
    try:
        result = exact_pvalues(tuple(args.counts))
    except ValueError as e:
        parser.error(str(e))
    result["alpha"] = str(args.alpha)
    result["retained_topologies_1_based"] = [i+1 for i, p in enumerate(result["soft"])
                                           if Q(p) > args.alpha]
    result["reject_star"] = Q(result["hard"]) <= args.alpha
    result["interpretation"] = "Non-rejection of the star does not establish a hard polytomy."
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
