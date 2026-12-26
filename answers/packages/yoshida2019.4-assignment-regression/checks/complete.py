#!/usr/bin/env python3
"""Terminating exact reference algorithm for arbitrary prescribed rank.

This is intentionally expensive. It enumerates matching covers and rational
basic feasible solutions; it never calls floating-point optimization, imposes
a guessed box, or stops at a branch cap. The paper's stronger running-time
bound uses a standard polynomial-time rational LP solver per indicator branch.
The reference implementation instead exposes a completely finite algorithm
whose only arithmetic is Python Fraction arithmetic.
"""

from __future__ import annotations

import argparse
from fractions import Fraction as Q
from itertools import combinations, product
import json
from pathlib import Path

from model import branch_lp, circuit_condition, distance, dot, matchings, minimal_covers


def rref(matrix, variables):
    """Exact reduced row echelon form of an augmented system."""
    rows = [[Q(v) for v in row] for row in matrix]
    pivots = []
    at = 0
    for col in range(variables):
        pivot = next((j for j in range(at, len(rows)) if rows[j][col]), None)
        if pivot is None:
            continue
        rows[at], rows[pivot] = rows[pivot], rows[at]
        scale = rows[at][col]
        rows[at] = [v / scale for v in rows[at]]
        for j in range(len(rows)):
            if j != at and rows[j][col]:
                scale = rows[j][col]
                rows[j] = [a - scale * b for a, b in zip(rows[j], rows[at])]
        pivots.append(col)
        at += 1
        if at == len(rows):
            break
    if any(not any(row[:variables]) and row[variables] for row in rows):
        return None
    return rows[:at], pivots


def affine_solution(equalities, rhs, variables):
    """Parametrize all solutions as offset + sum(column[j]*free[j])."""
    reduced = rref([list(a) + [b] for a, b in zip(equalities, rhs)], variables)
    if reduced is None:
        return None
    rows, pivots = reduced
    free = [j for j in range(variables) if j not in pivots]
    offset = [Q(0)] * variables
    columns = [[Q(int(i == j)) for i in range(variables)] for j in free]
    for row, pivot in zip(rows, pivots):
        offset[pivot] = row[-1]
        for column, j in zip(columns, free):
            column[pivot] = -row[j]
    return offset, columns


def exact_lp_bounded(c, A, b, E, d):
    """Exactly minimize a feasible, bounded-below rational LP in free variables.

    Return None for infeasibility. Boundedness is a proven precondition for
    every regression branch: all loss variables are nonnegative. We reduce
    equalities, split each remaining free variable into nonnegative parts,
    and add nonnegative slacks. The standard-form feasible set is pointed;
    a finite attained minimum therefore has a basic feasible minimizer.
    Enumerating all bases is complete even with redundant inequalities.
    """
    param = affine_solution(E, d, len(c))
    if param is None:
        return None
    offset, columns = param
    p = len(columns)
    constraints = {}
    for row, bound in zip(A, b):
        transformed = [dot(row, column) for column in columns]
        residual = Q(bound) - dot(row, offset)
        nonzero = next((v for v in transformed if v), None)
        if nonzero is None:
            if residual < 0:
                return None
            continue
        scale = abs(nonzero)
        key = tuple(v / scale for v in transformed)
        residual /= scale
        constraints[key] = min(residual, constraints.get(key, residual))
    reduced_c = [dot(c, column) for column in columns]
    if not constraints:
        if any(reduced_c):
            raise ValueError("LP is unbounded; bounded regression precondition violated")
        return dot(c, offset), offset, 1
    rows, rhs = list(constraints), list(constraints.values())
    h = len(rows)
    matrix = [list(a) + [-v for v in a] + [Q(int(i == j)) for j in range(h)]
              for i, a in enumerate(rows)]
    count_variables = 2 * p + h
    best = None
    bases_examined = 0
    for basis in combinations(range(count_variables), h):
        bases_examined += 1
        result = rref([[row[j] for j in basis] + [v] for row, v in zip(matrix, rhs)], h)
        if result is None or len(result[1]) != h:
            continue
        basic = [row[-1] for row in result[0]]
        if any(v < 0 for v in basic):
            continue
        vector = [Q(0)] * count_variables
        for j, v in zip(basis, basic):
            vector[j] = v
        free = [vector[j] - vector[p + j] for j in range(p)]
        point = [v + sum((column[i] * z for column, z in zip(columns, free)), Q(0))
                 for i, v in enumerate(offset)]
        assert all(dot(row, point) <= value for row, value in zip(A, b))
        assert all(dot(row, point) == value for row, value in zip(E, d))
        value = dot(c, point)
        if best is None or value < best[0]:
            best = value, point
    return None if best is None else (*best, bases_examined)


def add_gauges(lp, m, r, e):
    """Remove row-translation and fitted-point projective gauges exactly."""
    c, A, b, E, d = lp
    E, d = list(E), list(d)
    for coordinate in [i * e for i in range(r)] + [r * e + k * e for k in range(m)]:
        row = [Q(0)] * len(c)
        row[coordinate] = Q(1)
        E.append(row)
        d.append(Q(0))
    return c, A, b, E, d


def solve_complete(data, rank):
    """Uncapped finite algorithm. Exact arithmetic; no numerical oracle."""
    if not data or not data[0]:
        raise ValueError("provide a nonempty finite sample with at least one coordinate")
    data = [[Q(v) for v in row] for row in data]
    m, e = len(data), len(data[0])
    if any(len(row) != e for row in data) or not 1 <= rank <= e:
        raise ValueError("require rectangular data and 1 <= rank <= coordinate count")
    fs = matchings(rank, e)
    covers = minimal_covers(fs, e)
    best = None
    branches = bases = 0
    histogram = {}
    for selection in product(covers, repeat=m):
        lp = add_gauges(branch_lp(data, rank, selection, fs), m, rank, e)
        result = exact_lp_bounded(*lp)
        # Every regression branch is feasible at A=0, y=0 with sufficient t.
        assert result is not None
        value, point, examined = result
        branches += 1
        bases += examined
        histogram[str(value)] = histogram.get(str(value), 0) + 1
        if best is None or value < best[0]:
            best = value, point, selection
    value, point, selection = best
    presentation = [point[i * e:(i + 1) * e] for i in range(rank)]
    fitted = [point[rank * e + k * e:rank * e + (k + 1) * e] for k in range(m)]
    assert all(circuit_condition(presentation, y) for y in fitted)
    assert sum((distance(x, y) for x, y in zip(data, fitted)), Q(0)) == value
    return {
        "rank": rank, "ambient_coordinates": e, "sample_size": m,
        "optimum": str(value), "branches": branches,
        "rational_bases_examined": bases, "histogram": histogram,
        "presentation": [[str(v) for v in row] for row in presentation],
        "fitted_points": [[str(v) for v in row] for row in fitted],
        "covering_assignments": [[list(fs[j]) for j in cover] for cover in selection],
        "method": "Uncapped matching-cover and exact rational LP-basis enumeration.",
        "scope": "Complete finite algorithm; not a scalability or polynomial-time claim.",
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("data", type=Path)
    parser.add_argument("--rank", type=int, required=True)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    result = json.dumps(solve_complete(json.loads(args.data.read_text()), args.rank), indent=2) + "\n"
    if args.output:
        args.output.write_text(result)
    else:
        print(result, end="")


if __name__ == "__main__":
    main()
