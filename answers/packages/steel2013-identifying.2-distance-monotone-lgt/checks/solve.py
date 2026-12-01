#!/usr/bin/env python3
"""Exact reduced equations, numerically evaluated for a piecewise-constant profile.

Epoch lists run from the present toward the past. The algorithm applies their
backward value propagators in reverse order. Rates are per ordered species pair.
Numerical output is not an interval certificate; verify.py supplies an exact
rational certificate for the included strict counterexample.
"""
import argparse
import json
import math
from pathlib import Path

import numpy as np
from scipy.linalg import expm


def reduced_generator(shape, x, y, z):
    if shape == "caterpillar":
        return np.array([
            [-(2*x+4*y+3*z), z, -z, 0, z, 2*(x-y)],
            [z, -(2*x+2*y+5*z), y, y, 0, 2*(x-z)],
            [-z, y, -(3*y+5*z), 0, 0, 2*(y-z)],
            [0, y, 0, -(3*y+5*z), 0, 2*(y-z)],
            [z, 0, 0, 0, -(3*y+5*z), 0],
            [0, 0, 0, 0, 0, 0],
        ], dtype=float)
    if shape == "fork":
        return np.array([
            [-(2*x+6*z), -z, 2*(x-z)],
            [-z, -(2*y+6*z), 2*(y-z)],
            [0, 0, 0],
        ], dtype=float)
    raise ValueError("shape must be caterpillar or fork")


def probabilities(g, h=None):
    h = g if h is None else h
    return [(1+g+h)/3, (1-2*g+h)/3, (1+g-2*h)/3]


def three_gap(older):
    d = 1.0
    for e in reversed(older):
        y, z, t = e["close"], e["far"], e["duration"]
        if not all(math.isfinite(v) for v in (y, z, t)) or not (y >= z >= 0 and t >= 0):
            raise ValueError("older epoch requires finite close >= far >= 0, duration >= 0")
        k = 2*y+4*z
        if k:
            a = math.exp(-k*t)
            d = a*d + 2*(y-z)/k*(-math.expm1(-k*t))
    return d


def solve(data):
    shape = data["shape"]
    d = three_gap(data.get("older", []))
    h = np.array([1, 1, d, d, 0, 1] if shape == "caterpillar" else [1, d, 1], dtype=float)
    mass = 0.0
    safe = True
    for e in reversed(data["recent"]):
        x, y, z, t = (e[k] for k in ("x", "y", "z", "duration"))
        if not all(math.isfinite(v) for v in (x, y, z, t)) or not (x >= y >= z >= 0 and t >= 0):
            raise ValueError("recent epoch requires finite x >= y >= z >= 0, duration >= 0")
        h = expm(t*reduced_generator(shape, x, y, z)) @ h
        mass += (2*x+4*y+6*z+1)*t
        safe = safe and 2*y >= 3*z
    if shape == "caterpillar":
        triples = {
            "012: 01|2, 02|1, 12|0": probabilities(h[0]),
            "013: 01|3, 03|1, 13|0": probabilities(h[1]),
            "023: 02|3, 03|2, 23|0": probabilities(h[2], h[3]),
            "123: 12|3, 13|2, 23|1": probabilities(h[2], h[3]),
        }
        min_gap = min(h[0], h[1], h[2], h[3])
        sufficient = True
    else:
        triples = {
            "012: 01|2, 02|1, 12|0": probabilities(h[0]),
            "013: 01|3, 03|1, 13|0": probabilities(h[0]),
            "023: 23|0, 02|3, 03|2": probabilities(h[1]),
            "123: 23|1, 12|3, 13|2": probabilities(h[1]),
        }
        min_gap = min(h[:2])
        sufficient = safe
    return {
        "shape": shape,
        "older_gap": d,
        "reduced_coordinates": h[:-1].tolist(),
        "triple_probabilities": triples,
        "minimum_matching_gap": float(min_gap),
        "uniform_sufficient_condition": sufficient,
        "proved_gap_lower_bound_if_condition_holds": d*math.exp(-mass) if sufficient else None,
        "interpretation": "floating-point evaluation of exact reduced equations",
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    args = parser.parse_args()
    print(json.dumps(solve(json.loads(args.input.read_text())), indent=2))
