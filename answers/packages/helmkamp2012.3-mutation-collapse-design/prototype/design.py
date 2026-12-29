#!/usr/bin/env python3
"""Exact, prospective allocation for pairwise zero-collapse risk.

Inputs are rational (baseline, attenuation, rate) triples (b,c,lambda).
For MSC-JC use b=1/4 and c=3 exp(-lambda*tau)/4. The user supplies c;
no uncertified conversion of an irrational exponential is performed.
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass
from fractions import Fraction as F
import heapq
import json
from math import prod


@dataclass(frozen=True)
class Channel:
    b: F
    c: F
    lam: F

    def __post_init__(self):
        if self.b < 0 or self.c <= 0 or self.b + self.c > 1 or self.lam <= 0:
            raise ValueError("Require b>=0, c>0, b+c<=1, lambda>0")

    def table(self, maximum: int) -> list[F]:
        if maximum < 0:
            raise ValueError("Length must be nonnegative")
        q, power = [F(1)], F(1)
        for k in range(1, maximum + 1):
            power *= self.b + self.c
            q.append((power + self.lam * k * self.b * q[-1]) / (1 + self.lam * k))
        return q


def risk(channels: list[Channel], lengths: list[int]) -> F:
    if len(channels) != len(lengths) or any(k < 1 for k in lengths):
        raise ValueError("One positive site count per locus is required")
    return 1 - prod(1 - p.table(k)[k] for p, k in zip(channels, lengths))


def allocation_certificate(channels: list[Channel], lengths: list[int]) -> dict:
    if not channels or len(channels) != len(lengths) or any(k < 1 for k in lengths):
        raise ValueError("At least one locus, with a positive site count each")
    next_gain, last_gain, qs = [], [], []
    for p, k in zip(channels, lengths):
        q = p.table(k + 1)
        qs.append(q[k])
        next_gain.append((1 - q[k + 1]) / (1 - q[k]))
        if k > 1:
            last_gain.append((1 - q[k]) / (1 - q[k - 1]))
    bound = min(last_gain) if last_gain else None
    verified = bound is None or max(next_gain) <= bound
    exposure = sum(qs, F(0))
    actual = 1 - prod(1 - q for q in qs)
    return {
        "lengths": lengths,
        "total_sites": sum(lengths),
        "zero_probabilities": list(map(str, qs)),
        "risk": str(actual),
        "risk_decimal": float(actual),
        "exposure": str(exposure),
        "risk_lower": str(exposure / (1 + exposure)),
        "risk_upper": str(min(F(1), exposure)),
        "largest_available_gain": str(max(next_gain)),
        "smallest_last_selected_gain": None if bound is None else str(bound),
        "selected_domination_verified": verified,
    }


def optimize(channels: list[Channel], budget: int) -> dict:
    """Greedy optimum in O(m + (budget-m) log m) rational arithmetic steps."""
    m = len(channels)
    if m == 0 or budget < m:
        raise ValueError("Need at least one locus and at least one site per locus")
    lengths, qnow, qnext, powers, heap = [1] * m, [], [], [], []
    for i, p in enumerate(channels):
        q = p.table(2)
        qnow.append(q[1])
        qnext.append(q[2])
        powers.append((p.b + p.c) ** 2)
        heap.append((-(1 - q[2]) / (1 - q[1]), i))
    heapq.heapify(heap)
    for _ in range(budget - m):
        _, i = heapq.heappop(heap)
        p = channels[i]
        lengths[i] += 1
        qnow[i] = qnext[i]
        powers[i] *= p.b + p.c
        k = lengths[i] + 1
        qnext[i] = (powers[i] + p.lam * k * p.b * qnow[i]) / (1 + p.lam * k)
        heapq.heappush(heap, (-(1 - qnext[i]) / (1 - qnow[i]), i))
    answer = allocation_certificate(channels, lengths)
    if not answer["selected_domination_verified"]:
        raise ArithmeticError("Internal optimality certificate failed")
    return answer


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--channels", required=True,
                        help="semicolon-separated b,c,lambda rational triples")
    parser.add_argument("--budget", required=True, type=int)
    args = parser.parse_args()
    channels = [Channel(*map(F, item.split(","))) for item in args.channels.split(";")]
    print(json.dumps(optimize(channels, args.budget), indent=2))


if __name__ == "__main__":
    main()
