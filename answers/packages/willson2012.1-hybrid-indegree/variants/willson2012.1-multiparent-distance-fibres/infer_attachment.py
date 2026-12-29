"""Exact feasibility and reconstruction in the pseudometric attachment model.

The input matrix is ordered as root, hybrid tip, anchors in parent order,
then witnesses in the order of the zero-based parent indices in "witnesses".
Use integers, decimals or rational strings. No third-party libraries are needed.
"""
import argparse
from fractions import Fraction as F
import json
from pathlib import Path


def _value(row, x):
    """An affine row stores its constant first and its coefficients next."""
    return row[0] + sum(a * b for a, b in zip(row[1:], x))


def _eliminate(row, pivot, j):
    """Subtract a multiple of the pivot and omit the eliminated coefficient."""
    f = row[j] / pivot[j]
    return tuple(v - f * pivot[i] for i, v in enumerate(row) if i != j)


def feasible_point(n, equations, inequalities):
    """Solve exact affine equations and strict or weak lower bounds of zero.

    Equality pivots precede Fourier-Motzkin elimination. Choose each remaining
    coordinate to limit the number of pairs formed at that step.
    """
    eq = [r for r in equations if any(r)]
    if any(not any(r[1:]) for r in eq):
        return None
    bounds = {}
    for r, strict in inequalities:
        scale = next((abs(a) for a in r[1:] if a), None)
        if scale is None:
            if r[0] < 0 or (strict and not r[0]):
                return None
            continue
        slope = tuple(a / scale for a in r[1:])
        item = (r[0] / scale, not strict)
        if slope not in bounds or item < bounds[slope]:
            bounds[slope] = item
    if n == 0:
        return ()
    rows = [((c,) + a, not closed) for a, (c, closed) in bounds.items()]
    if eq:
        pivot = eq[0]
        j = next(i for i in range(1, n + 1) if pivot[i])
        reduced = [_eliminate(r, pivot, j) for r in eq[1:]]
        limits = [(_eliminate(r, pivot, j), strict) for r, strict in rows]
    else:
        def cost(i):
            return sum(r[i] > 0 for r, _ in rows) * sum(r[i] < 0 for r, _ in rows)

        j = min(range(1, n + 1), key=cost)
        reduced = []
        lower = [(r, s) for r, s in rows if r[j] > 0]
        upper = [(r, s) for r, s in rows if r[j] < 0]
        limits = [(r[:j] + r[j+1:], s) for r, s in rows if not r[j]]
        limits.extend((_eliminate(r, a, j), sr or sa)
                      for r, sr in lower for a, sa in upper)
    x = feasible_point(n - 1, reduced, limits)
    if x is None:
        return None

    def threshold(r):
        return -_value(r[:j] + r[j+1:], x) / r[j]

    if eq:
        value = threshold(pivot)
    elif lower and upper:
        value = (max(threshold(r) for r, _ in lower) + min(threshold(r) for r, _ in upper)) / 2
    elif lower:
        value = max(threshold(r) for r, _ in lower) + 1
    elif upper:
        value = min(threshold(r) for r, _ in upper) - 1
    else:
        value = F(0)
    result = x[:j-1] + (value,) + x[j-1:]
    if any(_value(r, result) for r in eq) or any(
            not (_value(r, result) > 0 if s else _value(r, result) >= 0) for r, s in rows):
        raise ArithmeticError("Inconsistent elimination certificate")
    return result


def read_matrix(spec):
    n = spec["parents"]
    marked = spec.get("witnesses", [])
    if type(n) is not int or n < 2 or any(type(i) is not int or i not in range(n) for i in marked):
        raise ValueError("Expected at least two parents and valid witness indices")
    if len(set(marked)) != len(marked):
        raise ValueError("Repeated witness index")
    matrix = [tuple(map(F, row)) for row in spec["matrix"]]
    m = n + 2 + len(marked)
    if len(matrix) != m or any(len(row) != m for row in matrix):
        raise ValueError("Matrix size disagrees with parents or witnesses")
    if any(matrix[i][j] != matrix[j][i] or matrix[i][j] < 0 or (i == j and matrix[i][j])
           for i in range(m) for j in range(m)):
        raise ValueError("Expected a symmetric nonnegative matrix with zero diagonal")
    fixed, lengths = {}, {}
    for k, i in enumerate(marked, start=n + 2):
        a = i + 2
        b = (matrix[0][a] + matrix[a][k] - matrix[0][k]) / 2
        d = matrix[a][k] - b
        if min(b, d) < 0 or any(matrix[j][k] != matrix[j][a] - b + d
                                 for j in range(m) if j not in (a, k)):
            raise ValueError("Inconsistent private witness")
        fixed[i], lengths[i] = b, d
    return n, matrix, fixed, lengths


def infer(spec):
    n, matrix, fixed, lengths = read_matrix(spec)
    indices = range(n)
    root = matrix[0][2:n+2]
    y = matrix[0][1]
    cross = [r[2:n+2] for r in matrix[2:n+2]]
    hybrid = matrix[1][2:n+2]
    if any(cross[i][j] > root[i] + root[j] for i in indices for j in indices):
        return {"feasible": False}

    # Positive probabilities allow a single upper bound for each private length.
    caps = []
    for i in indices:
        bounds = [root[i]]
        for j in indices:
            if i == j:
                continue
            bounds.append((cross[i][j] + root[i] - root[j]) / 2)
            for k in range(j):
                if k != i:
                    bounds.append((cross[i][j] + cross[i][k] - cross[j][k]) / 2)
        caps.append(min(bounds))

    def coordinates(p):
        mean = sum(p[i] * root[i] for i in indices)
        w = [(hybrid[i] - y + mean - sum(p[j] * cross[i][j] for j in indices)) / 2
             for i in indices]
        return w, y - mean + sum(w)

    def constraints(p):
        w, child = coordinates(p)
        equalities = [sum(p) - 1] + [w[i] - p[i] * b for i, b in fixed.items()]
        weak = [child] + w + [p[i] * caps[i] - w[i] for i in indices]
        return equalities + weak + list(p)

    # Values at the origin and coordinate vectors give the affine coefficients.
    zero = tuple(F(0) for _ in indices)
    axes = [tuple(F(i == j) for j in indices) for i in indices]
    offset = constraints(zero)
    columns = [constraints(e) for e in axes]
    rows = [(v,) + tuple(col[k] - v for col in columns) for k, v in enumerate(offset)]
    start = 1 + len(fixed)
    eq = rows[:start]
    limits = [(r, False) for r in rows[start:-n]] + [(r, True) for r in rows[-n:]]
    p = feasible_point(n, eq, limits)
    if p is None:
        return {"feasible": False}
    if "probabilities" in spec:
        p = tuple(map(F, spec["probabilities"]))
        if (len(p) != n or any(_value(r, p) for r in eq)
                or any(_value(r, p) < 0 for r, _ in limits) or min(p) <= 0):
            raise ValueError("Proposed probabilities are outside the fibre")

    def decode(q):
        w, child = coordinates(q)
        b = [w[i] / q[i] for i in indices]
        depth = [root[i] - b[i] for i in indices]
        pair = [[cross[i][j] - b[i] - b[j] if i != j else F(0) for j in indices]
                for i in indices]
        return dict(probabilities=q, depth=depth, cross=pair, pendant=b, child=child,
                    witnesses=lengths)

    # A second law must differ strictly in at least one coordinate.
    for i in indices:
        for sign in (1, -1):
            extra = (-sign * p[i],) + tuple(sign * x for x in axes[i])
            q = feasible_point(n, eq, limits + [(extra, True)])
            if q is not None:
                return dict(feasible=True, unique=False, solution=decode(p), other=decode(q))
    return dict(feasible=True, unique=True, solution=decode(p))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    args = parser.parse_args()
    try:
        answer = infer(json.loads(args.input.read_text(), parse_float=F))
    except (ArithmeticError, ValueError, KeyError, TypeError, OSError) as exc:
        parser.error(str(exc))
    print(json.dumps(answer, indent=2, default=str))


if __name__ == "__main__":
    main()
