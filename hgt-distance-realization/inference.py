"""Exact construction and calibrated inversion for serial HGT distance networks.

Use JSON rational numbers (integers or fraction strings). A stage lists its
pulses from newest to oldest. A donor index refers to the sorted taxon order.
All depths are coordinates on the same scale, increasing towards the tips.
"""
from __future__ import annotations

import argparse
from fractions import Fraction as F
from itertools import combinations
import json
from pathlib import Path


def solve(matrix, rhs):
    """Solve a nonsingular square system by exact Gaussian elimination."""
    rows = [list(row) + [x] for row, x in zip(matrix, rhs)]
    n = len(rhs)
    for j in range(n):
        pivot = next((i for i in range(j, n) if rows[i][j]), None)
        if pivot is None:
            raise ValueError("Singular calibration matrix")
        rows[j], rows[pivot] = rows[pivot], rows[j]
        scale = rows[j][j]
        rows[j] = [v / scale for v in rows[j]]
        for i in range(n):
            if i != j and rows[i][j]:
                factor = rows[i][j]
                rows[i] = [v - factor * u for v, u in zip(rows[i], rows[j])]
    return [row[-1] for row in rows]


def distances_to_shared(distances, tips):
    return [[(a + b - distances[i][j]) / 2 for j, b in enumerate(tips)]
            for i, a in enumerate(tips)]


def read_distances(raw):
    d = [[F(str(value)) for value in row] for row in raw]
    n = len(d)
    if n < 2 or any(len(row) != n for row in d):
        raise ValueError("Expected a square distance matrix on at least two taxa")
    if any(d[i][i] for i in range(n)) or any(
            d[i][j] != d[j][i] or d[i][j] <= 0 for i, j in combinations(range(n), 2)):
        raise ValueError("Expected a symmetric distance matrix with positive off-diagonals")
    return d


def fit(distances, tips, stages, *, allow_absent=False):
    """Return unique pulse probabilities on a calibrated complete scaffold."""
    d = read_distances(distances)
    tips = list(map(F, tips))
    n = len(d)
    if len(tips) != n or len(stages) != n - 1:
        raise ValueError("Expected n tip depths and n-1 stages")
    shared = distances_to_shared(d, tips)
    last = [None] * n
    fitted = []
    previous_root = None
    for z, stage in enumerate(stages, 1):
        r = F(stage["root"])
        times = list(map(F, stage["depths"]))
        if len(times) != z or len(set(times)) != z:
            raise ValueError("Expected one distinct pulse depth per old taxon")
        if previous_root is not None and r >= previous_root:
            raise ValueError("New outgroup root must be above the previous root")
        if any(not r < a < min(tips[i], tips[z]) or
               (last[i] is not None and a <= last[i]) for i, a in enumerate(times)):
            raise ValueError("Pulse outside a free terminal segment")
        k = [[(times[i] if i == j else shared[i][j]) - r for j in range(z)]
             for i in range(z)]
        weights = solve(k, [shared[i][z] - r for i in range(z)])
        if min(weights) < 0 or (not allow_absent and min(weights) == 0) or sum(weights) >= 1:
            raise ValueError(f"Distance row {z} is outside the selected inheritance simplex")
        remaining = F(1)
        pulses = []
        for i in sorted(range(z), key=times.__getitem__, reverse=True):
            pulses.append({"donor": i, "depth": times[i], "gamma": weights[i] / remaining})
            remaining -= weights[i]
        fitted.append({"root": r, "pulses": pulses})
        last[:z] = times
        last[z] = max(times)
        previous_root = r
    return fitted


def realize(raw):
    """Construct a calibrated HGT network for a positive additive tree metric."""
    d = read_distances(raw)
    n = len(d)
    def ultrametric_triple(i, j, k):
        a, b, c = sorted((d[i][j], d[i][k], d[j][k]))
        return b == c
    if all(ultrametric_triple(*triple) for triple in combinations(range(n), 3)):
        tips = [max(map(max, d)) / 2] * n
    else:
        pendant = min((d[0][i] + d[0][j] - d[i][j]) / 2
                      for i, j in combinations(range(1, n), 2))
        if pendant <= 0:
            raise ValueError("Taxon 0 has no positive pendant edge")
        tips = [pendant / 2] + [d[0][i] - pendant / 2 for i in range(1, n)]
    order = sorted(range(n), key=tips.__getitem__)
    tips = [tips[i] for i in order]
    d = [[d[i][j] for j in order] for i in order]
    s = distances_to_shared(d, tips)
    for i, j, k in combinations(range(n), 3):
        a, b, c = sorted((s[i][j], s[i][k], s[j][k]))
        if a != b:
            raise ValueError("The distances do not form an additive tree metric")
    lower = [max([F(0)] + [s[i][j] for j in range(n) if i != j]) for i in range(n)]
    if any(x >= u for x, u in zip(lower, tips)):
        raise ValueError("All taxa must have positive pendant length")
    stages = []
    for z in range(1, n):
        times = []
        for i in range(z):
            a = (lower[i] + tips[i]) / 2
            while a in times:
                a = (a + tips[i]) / 2
            times.append(a)
        stages.append({"root": F(-z), "depths": times})
        lower[:z] = times
        lower[z] = max(lower[z], max(times))
    return {"order": order, "tips": tips, "stages": fit(d, tips, stages)}


def forward(net):
    """Average distances by conditioning on the first accepted parental arc."""
    tips = list(map(F, net["tips"]))
    s = [[F(0)] * len(tips) for _ in tips]
    for z, stage in enumerate(net["stages"], 1):
        r = F(stage["root"])
        for i in range(z):
            value = r
            for pulse in reversed(stage["pulses"]):
                j, a, g = pulse["donor"], F(pulse["depth"]), F(pulse["gamma"])
                chosen = a if i == j else s[i][j]
                value = g * chosen + (1 - g) * value
            s[i][z] = s[z][i] = value
    return [[F(0) if i == j else u + v - 2*s[i][j]
             for j, v in enumerate(tips)] for i, u in enumerate(tips)]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=["realize", "fit", "forward"])
    parser.add_argument("input", type=Path)
    args = parser.parse_args()
    payload = json.loads(args.input.read_text(), parse_float=F)
    if args.mode == "realize":
        result = realize(payload["distances"])
    elif args.mode == "fit":
        result = fit(payload["distances"], payload["tips"], payload["stages"],
                     allow_absent=payload.get("allow_absent", False))
    else:
        result = forward(payload)
    print(json.dumps(result, default=str, indent=2))


if __name__ == "__main__":
    main()
