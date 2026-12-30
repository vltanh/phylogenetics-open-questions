"""Recover saturated splits from an exact categorical NANUQ distance matrix.

Rows are indexed by increasing quartets. Coordinates correspond to 01, 02,
03 paired with the complementary pair. Pass a square JSON array or an object
with field D on standard input. Use integers or strings for rational numbers.
The small exact feasibility solver uses Bland's rule. For large instances one
can supply an exact LP solution to recover() as the rows argument.
"""

from fractions import Fraction as F
from itertools import combinations
from math import comb
import json
import sys


def index(q, x, y):
    a, b = sorted((q.index(x), q.index(y)))
    return b - 1 if a == 0 else 5 - a - b


def parse_distance(raw):
    n = len(raw)
    if n < 4 or any(len(row) != n for row in raw):
        raise ValueError('expected a square matrix of order at least four')
    if any(type(v) not in (int, str, F) for row in raw for v in row):
        raise ValueError('use exact rational entries')
    D = [[F(v) for v in row] for row in raw]
    if any(D[i][i] for i in range(n)) or any(
            D[i][j] != D[j][i] for i, j in combinations(range(n), 2)):
        raise ValueError('expected zero diagonal and symmetry')
    return D


def synthesize(n, rows):
    D = [[F(2 * (n - 2)) if x != y else F(0) for x in range(n)]
         for y in range(n)]
    for q in combinations(range(n), 4):
        p = rows[q]
        if len(p) != 3 or min(p) < 0 or sum(p) != 1:
            raise ValueError('invalid row')
        for x, y in combinations(q, 2):
            D[x][y] += 2 * (1 - p[index(q, x, y)])
            D[y][x] = D[x][y]
    return D


def feasible(m, equations):
    """Solve Ax=b with b nonnegative and x nonnegative by phase I simplex."""
    basis = list(range(m, m + len(equations)))
    rows = []
    for k, (a, b) in enumerate(equations):
        if b < 0:
            raise ValueError('pair score above maximum')
        rows.append(({**a, basis[k]: F(1)}, F(b)))
    while True:
        # Negative reduced costs are positive column sums on artificial
        # basic rows, less the indicator of an artificial column.
        gain = {}
        for i, (a, _) in enumerate(rows):
            if basis[i] >= m:
                for j, v in a.items():
                    gain[j] = gain.get(j, 0) + v
        enter = min((j for j, g in gain.items() if g > int(j >= m)), default=None)
        if enter is None:
            break
        _, _, k = min((b / a[enter], basis[i], i)
                      for i, (a, b) in enumerate(rows) if a.get(enter, 0) > 0)
        a, b = rows[k]
        u = a[enter]
        step = {j: v / u for j, v in a.items()}
        rhs = b / u
        basis[k] = enter
        rows[k] = step, rhs
        for i, (a, b) in enumerate(rows):
            if i == k or enter not in a:
                continue
            u = a[enter]
            for j, v in step.items():
                a[j] = a.get(j, 0) - u * v
                if not a[j]:
                    del a[j]
            rows[i] = a, b - u * rhs
    x = [F(0)] * m
    for j, (_, b) in zip(basis, rows):
        if j < m:
            x[j] = b
        elif b:
            raise ValueError('matrix has no feasible quartet representation')
    return x


def lift(D):
    n = len(D)
    quads = list(combinations(range(n), 4))
    equations = [({3 * k + j: F(1) for j in range(3)}, 1)
                 for k in range(len(quads))]
    for x, y in combinations(range(n), 2):
        a = {3 * k + index(q, x, y): F(1) for k, q in enumerate(quads)
             if x in q and y in q}
        equations.append((a, comb(n - 2, 2) - (D[x][y] - 2 * (n - 2)) / 2))
    sol = feasible(3 * len(quads), equations)
    return {q: tuple(sol[3*k:3*k+3]) for k, q in enumerate(quads)}


def deficit(D, side):
    n = len(D)
    a, b = len(side), n - len(side)
    bound = (2 * (n - 2) * a * b + 4 * (a * comb(b, 3) + b * comb(a, 3))
             + 8 * comb(a, 2) * comb(b, 2))
    return bound - sum(D[x][y] for x in side for y in range(n) if y not in side)


def recover(raw, root=0, rows=None):
    D = parse_distance(raw)
    n = len(D)
    if root not in range(n):
        raise ValueError('invalid anchor')
    if rows is None:
        rows = lift(D)
    else:
        rows = {q: tuple(map(F, p)) for q, p in rows.items()}
    if synthesize(n, rows) != D:
        raise ValueError('inexact quartet representation')
    U = set(range(n)) - {root}

    def anchored(x, y, z):
        q = tuple(sorted((x, y, z, root)))
        return rows[q][index(q, x, y)] == 1

    splits = set()
    for x, y in combinations(U, 2):
        side = {x, y}
        while True:
            extra = {z for z in U - side if any(
                not anchored(i, j, z) for i, j in combinations(side, 2))}
            if not extra:
                break
            side.update(extra)
        if len(side) <= n - 2 and deficit(D, side) == 0:
            splits.add(tuple(sorted(side)))
    return sorted(splits)


if __name__ == '__main__':
    data = json.load(sys.stdin)
    matrix = data['D'] if isinstance(data, dict) else data
    print(json.dumps({'anchor': 0, 'sides_away_from_anchor': recover(matrix)}))
