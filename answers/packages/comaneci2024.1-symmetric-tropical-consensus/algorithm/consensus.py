#!/usr/bin/env python3
"""Two LPs and explicit tropical-hull projection, with exact rational LP certificates.

SciPy/HiGHS proposes solutions. Every accepted LP result is checked over Fraction:
primal feasibility, dual feasibility, stationarity and equality of objectives. If
rational reconstruction fails, the program raises instead of accepting a tolerance.
The certificate checker and this implementation are not extracted from Lean.
"""
from __future__ import annotations

import argparse
import json
from fractions import Fraction as Q
from pathlib import Path


def rational(x):
    return x if isinstance(x, Q) else Q(str(x))


def require(condition, message):
    """Keep certificate checks active even when Python is run with -O."""
    if not condition:
        raise ArithmeticError(message)


def check_certificate(rows, rhs, cost, primal, dual):
    """Minimize c*x with A*x <= b and free variables. Dual multipliers are <= 0."""
    require(len(primal) == len(cost) and len(dual) == len(rows) == len(rhs),
            "certificate dimension mismatch")
    require(all(v <= 0 for v in dual), "dual sign violation")
    for row, b in zip(rows, rhs):
        require(sum((a * primal[j] for j, a in row.items()), Q(0)) <= b,
                "primal violation")
    stationarity = [Q(0) for _ in cost]
    for row, lam in zip(rows, dual):
        for j, a in row.items():
            stationarity[j] += lam * a
    require(stationarity == cost, "dual stationarity violation")
    pv = sum((a * x for a, x in zip(cost, primal)), Q(0))
    dv = sum((b * y for b, y in zip(rhs, dual)), Q(0))
    require(pv == dv, "duality gap")
    return pv


def solve_certified_lp(rows, rhs, cost, max_denominator=10**7):
    import numpy as np
    from scipy.optimize import linprog
    from scipy.sparse import coo_matrix

    ii, jj, aa = [], [], []
    for i, row in enumerate(rows):
        for j, a in row.items():
            ii.append(i)
            jj.append(j)
            aa.append(float(a))
    A = coo_matrix((aa, (ii, jj)), shape=(len(rows), len(cost))).tocsr()
    ans = linprog(np.array([float(c) for c in cost]), A_ub=A,
                  b_ub=np.array([float(b) for b in rhs]),
                  bounds=[(None, None)] * len(cost), method="highs")
    if not ans.success:
        raise RuntimeError(ans.message)
    recover = lambda a: [Q(float(v)).limit_denominator(max_denominator) for v in a]
    primal, dual = recover(ans.x), recover(ans.ineqlin.marginals)
    try:
        value = check_certificate(rows, rhs, cost, primal, dual)
    except ArithmeticError as error:
        raise ArithmeticError("Rational reconstruction did not certify this LP; "
                              "no approximate result was accepted.") from error
    return primal, dual, value


def distance(x, y):
    d = [a - b for a, b in zip(x, y)]
    return max(d) - min(d)


def loss(sample, x):
    return sum((distance(x, v) for v in sample), Q(0))


def is_ultrametric(matrix):
    n = len(matrix)
    return (all(matrix[i][j] == matrix[j][i] for i in range(n) for j in range(n))
            and all(matrix[i][j] <= max(matrix[i][k], matrix[j][k])
                    for i in range(n) for j in range(n) for k in range(n)
                    if len({i, j, k}) == 3))


def hull_projection(sample, vector, n):
    coefficients = [min(a - b for a, b in zip(vector, v)) for v in sample]
    out = [max(v[i] + c for v, c in zip(sample, coefficients))
           for i in range(len(vector))]
    pairs = [(i, j) for i in range(n) for j in range(n) if i != j]
    matrix = [[Q(0) for _ in range(n)] for _ in range(n)]
    for (i, j), a in zip(pairs, out):
        matrix[i][j] = a
    require(is_ultrametric(matrix), "projected vector is not an ultrametric")
    require(all(a <= b for a, b in zip(out, vector)), "projection exceeds ceiling")
    return matrix, out, coefficients


def consensus(matrices):
    matrices = [[[rational(x) for x in row] for row in mat] for mat in matrices]
    if not matrices or len(matrices[0]) < 2:
        raise ValueError("Require at least one tree and at least two taxa.")
    n = len(matrices[0])
    if not all(len(mat) == n and all(len(row) == n for row in mat)
               and is_ultrametric(mat) for mat in matrices):
        raise ValueError("Inputs must be symmetric ultrametric matrices on the same taxa.")
    pairs = [(i, j) for i in range(n) for j in range(n) if i != j]
    sample = [[mat[i][j] for i, j in pairs] for mat in matrices]
    q, m = len(pairs), len(sample)
    rows, rhs = [], []
    for s, v in enumerate(sample):
        for j, a in enumerate(v):
            rows.append({j: Q(1), q + s: Q(-1)})
            rhs.append(a)
            rows.append({j: Q(-1), q + m + s: Q(1)})
            rhs.append(-a)
    for j in range(q):
        rows.append({j: Q(1)})
        rhs.append(Q(0))
    first_cost = [Q(0)] * q + [Q(1)] * m + [Q(-1)] * m
    p1, d1, gamma = solve_certified_lp(rows, rhs, first_cost)
    stage2_rows = rows + [{j: c for j, c in enumerate(first_cost) if c}]
    stage2_rhs = rhs + [gamma]
    second_cost = [Q(-1)] * q + [Q(0)] * (2 * m)
    p2, d2, value2 = solve_certified_lp(stage2_rows, stage2_rhs, second_cost)
    greatest = p2[:q]
    matrix, chosen, coefficients = hull_projection(sample, greatest, n)
    require(loss(sample, greatest) == gamma, "ambient optimum loss mismatch")
    require(loss(sample, chosen) == gamma, "consensus loss mismatch")
    require(max(chosen) == 0, "consensus normalization mismatch")
    return {
        "taxa": n,
        "sample_size": m,
        "minimum_loss": str(gamma),
        "greatest_ambient_fw": [str(x) for x in greatest],
        "consensus_matrix_max_normalized": [[str(x) for x in row] for row in matrix],
        "tropical_coefficients": [str(x) for x in coefficients],
        "certificate": {
            "input": [[[str(x) for x in row] for row in mat] for mat in matrices],
            "stage1": {"primal": [str(x) for x in p1], "dual": [str(x) for x in d1]},
            "stage2": {"primal": [str(x) for x in p2], "dual": [str(x) for x in d2],
                       "objective": str(value2)},
        },
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path, help="JSON list of ultrametric matrices; rational strings accepted")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    result = consensus(json.loads(args.input.read_text()))
    data = json.dumps(result, indent=2) + "\n"
    if args.output:
        args.output.write_text(data)
    else:
        print(data, end="")


if __name__ == "__main__":
    main()
