#!/usr/bin/env python3
"""Exact correction of recorded finite observation designs; standard library only.

Input matrices are column stochastic: matrix[observed][latent]. Four square,
nonsingular matrices are required per design. Frequencies may be fractional.
All decimal/fraction strings are read as exact rational numbers.
"""
from __future__ import annotations

import argparse
import itertools
import json
from fractions import Fraction as F


def inverse(matrix):
    n = len(matrix)
    if any(len(row) != n for row in matrix):
        raise ValueError("Channels must be square")
    a = [[F(z) for z in row] + [F(i == j) for j in range(n)]
         for i, row in enumerate(matrix)]
    for j in range(n):
        pivot = next((i for i in range(j, n) if a[i][j]), None)
        if pivot is None:
            raise ValueError("A channel is singular; this decoder is unavailable")
        a[j], a[pivot] = a[pivot], a[j]
        scale = a[j][j]
        a[j] = [z / scale for z in a[j]]
        for i in range(n):
            if i != j:
                scale = a[i][j]
                a[i] = [x - scale*y for x, y in zip(a[i], a[j])]
    return [row[n:] for row in a]


def apply_axis(p, matrix, axis, k):
    out = {x: F(0) for x in itertools.product(range(k), repeat=4)}
    for x, mass in p.items():
        for y in range(k):
            z = x[:axis] + (y,) + x[axis+1:]
            out[z] += matrix[y][x[axis]] * mass
    return out


def apply_product(p, matrices, k):
    for axis, matrix in enumerate(matrices):
        p = apply_axis(p, matrix, axis, k)
    return p


def column_bound(matrix):
    return max(sum(abs(row[j]) for row in matrix) for j in range(len(matrix)))


def correct(data):
    alphabet = data["alphabet"]
    k = len(alphabet)
    if k < 2 or len(set(alphabet)) != k:
        raise ValueError("The alphabet must contain distinct symbols")
    index = {v: i for i, v in enumerate(alphabet)}
    patterns = list(itertools.product(range(k), repeat=4))
    decoded = {x: F(0) for x in patterns}
    errors = F(0)
    bounds = {}
    weights = F(0)
    for stratum in data["strata"]:
        design = stratum["design"]
        matrices = [[[F(z) for z in row] for row in m]
                    for m in data["channels"][design]]
        if len(matrices) != 4 or any(len(m) != k for m in matrices):
            raise ValueError("Each design needs four k-by-k matrices")
        for m in matrices:
            if any(len(row) != k for row in m):
                raise ValueError("Channel dimensions differ from alphabet size")
            if any(z < 0 for row in m for z in row):
                raise ValueError("Channel entries must be nonnegative")
            if any(sum(row[j] for row in m) != 1 for j in range(k)):
                raise ValueError("Channel columns must sum to one")
        inverses = [inverse(m) for m in matrices]
        L = F(1)
        for m in inverses:
            L *= column_bound(m)
        bounds[design] = str(L)
        weight = F(stratum["weight"])
        if weight < 0:
            raise ValueError("Stratum weights must be nonnegative")
        weights += weight
        p = {x: F(0) for x in patterns}
        for item in stratum["frequencies"]:
            x = tuple(index[v] for v in item["pattern"])
            if len(x) != 4:
                raise ValueError("Every pattern needs four symbols")
            mass = F(item["mass"])
            if mass < 0:
                raise ValueError("Observed frequencies must be nonnegative")
            p[x] += mass
        if sum(p.values()) != 1:
            raise ValueError("Each stratum's frequencies must sum to one")
        q = apply_product(p, inverses, k)
        for x in patterns:
            decoded[x] += weight*q[x]
        error = F(stratum.get("l1_error_bound", "0"))
        if error < 0:
            raise ValueError("Error bounds must be nonnegative")
        errors += weight*L*error
    if weights != 1:
        raise ValueError("Stratum weights must sum to one")
    return {
        "alphabet": alphabet,
        "corrected_frequencies": [
            {"pattern": [alphabet[i] for i in x], "mass": str(decoded[x])}
            for x in patterns if decoded[x]
        ],
        "mass": str(sum(decoded.values())),
        "decoder_column_bounds": bounds,
        "deterministic_l1_error_bound": str(errors),
        "negative_entries": sum(v < 0 for v in decoded.values()),
        "note": ("Correction can produce signed empirical frequencies. Do not clip them "
                 "without accounting for that additional operation. The error bound "
                 "uses the supplied, externally justified per-stratum bounds."),
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", help="JSON observation designs and stratum frequencies")
    args = parser.parse_args()
    with open(args.input, encoding="utf-8") as stream:
        result = correct(json.load(stream))
    print(json.dumps(result, indent=2))
