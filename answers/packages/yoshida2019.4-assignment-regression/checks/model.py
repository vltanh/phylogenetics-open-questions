#!/usr/bin/env python3
"""Exact model construction and small-instance certification.

The LP exporter emits genuine indicator constraints, with no guessed big-M
constant or presentation-coordinate bound.  The optional reference solver
enumerates minimal covering families of assignments, asks SciPy for each LP
optimum, and accepts an optimum only after Fraction arithmetic has checked
both its primal and dual certificates exactly.  It is intended for small
validation instances, not as a fast general solver.
"""

from __future__ import annotations

import argparse
from fractions import Fraction as Q
from itertools import combinations, permutations, product
import json
from pathlib import Path


def distance(x, y):
    d = [a - b for a, b in zip(x, y)]
    return max(d) - min(d)


def matchings(r, e):
    return list(permutations(range(e), r))


def weight(w, f):
    return sum(w[i][j] for i, j in enumerate(f))


def loop_free(w):
    r, e = len(w), len(w[0])
    fs = matchings(r, e)
    maximum = max(weight(w, f) for f in fs)
    return set().union(*(set(f) for f in fs if weight(w, f) == maximum)) == set(range(e))


def circuit_condition(A, y):
    """Independent original maximal-minor circuit implementation."""
    r, e = len(A), len(A[0])
    p = {B: max(weight(A, f) for f in permutations(B)) for B in combinations(range(e), r)}
    for S in combinations(range(e), r + 1):
        terms = [p[tuple(k for k in S if k != j)] + y[j] for j in S]
        if terms.count(max(terms)) == 1:
            return False
    return True


def _lin(terms):
    """LP-format linear expression, with exact rational coefficients."""
    out = []
    for c, v in terms:
        c = Q(c)
        if not c:
            continue
        sign = "+" if c > 0 else "-"
        magnitude = abs(c)
        number = str(magnitude.numerator) if magnitude.denominator == 1 else f"{float(magnitude):.17g}"
        out.append(f"{sign} {number} {v}")
    return " ".join(out) or "0"


def indicator_lp(data, r):
    """Return a polynomial-size LP-format model with binary indicators.

    Input coordinates must be integers for the exported text to preserve
    their exact value.  Rational input can be scaled to integers first.
    Gurobi/SCIP-style syntax `z = 1 -> linear equality` is used.  No solver
    has been run merely by exporting this model.
    """
    m, e = len(data), len(data[0])
    if not (1 <= r <= e) or any(len(x) != e for x in data):
        raise ValueError("require a rectangular nonempty sample and 1 <= rank <= dimension")
    if any(Q(v).denominator != 1 for row in data for v in row):
        raise ValueError("scale rational coordinates to integers before LP export")
    lines = ["\\ Assignment formulation of finite Stiefel tropical regression",
             "Minimize", " obj: " + _lin((1, f"t_{k}") for k in range(m)), "Subject To"]
    free, binary = [], []
    free += [f"A_{i}_{j}" for i in range(r) for j in range(e)]
    for k, x in enumerate(data):
        free += [f"y_{k}_{j}" for j in range(e)] + [f"a_{k}_{i}" for i in range(r)]
        free += [f"s_{k}_{q}_{i}" for q in range(e) for i in range(r)]
        for i in range(r):
            for j in range(e):
                expr = _lin([(1, f"A_{i}_{j}"), (-1, f"y_{k}_{j}"),
                             (-1, f"a_{k}_{i}"), (-1, f"b_{k}_{j}")])
                lines.append(f" dual_{k}_{i}_{j}: {expr} <= 0")
        for q in range(e):
            for i in range(r):
                lines.append(f" row_{k}_{q}_{i}: " + _lin((1, f"z_{k}_{q}_{i}_{j}") for j in range(e)) + " = 1")
            for j in range(e):
                lines.append(f" col_{k}_{q}_{j}: " + _lin((1, f"z_{k}_{q}_{i}_{j}") for i in range(r)) + " <= 1")
            lines.append(f" cover_{k}_{q}: " + _lin((1, f"z_{k}_{q}_{i}_{q}") for i in range(r)) + " = 1")
            for i in range(r):
                for j in range(e):
                    z = f"z_{k}_{q}_{i}_{j}"
                    binary.append(z)
                    expr = _lin([(1, f"s_{k}_{q}_{i}"), (-1, f"A_{i}_{j}"), (1, f"y_{k}_{j}")])
                    lines.append(f" value_{k}_{q}_{i}_{j}: {z} = 1 -> {expr} = 0")
            terms = [(1, f"s_{k}_{q}_{i}") for i in range(r)]
            terms += [(-1, f"a_{k}_{i}") for i in range(r)] + [(-1, f"b_{k}_{j}") for j in range(e)]
            lines.append(f" optimum_{k}_{q}: " + _lin(terms) + " = 0")
        for j in range(e):
            for l in range(e):
                expr = _lin([(-1, f"y_{k}_{j}"), (1, f"y_{k}_{l}"), (-1, f"t_{k}")])
                lines.append(f" loss_{k}_{j}_{l}: {expr} <= {int(x[l] - x[j])}")
    lines.append("Bounds")
    lines.extend(f" {v} free" for v in free)
    lines += [f" 0 <= b_{k}_{j}" for k in range(m) for j in range(e)]
    lines += [f" 0 <= t_{k}" for k in range(m)]
    lines.append("Binary")
    lines += [" " + z for z in binary]
    lines.append("End")
    return "\n".join(lines) + "\n"


def minimal_covers(fs, e):
    """All inclusion-minimal subfamilies whose column union is all e columns."""
    target = set(range(e))
    out = []
    # A minimal cover has at most e members: each member owns a private column.
    for k in range(1, e + 1):
        for ids in combinations(range(len(fs)), k):
            if any(set(old) <= set(ids) for old in out):
                continue
            if set().union(*(set(fs[a]) for a in ids)) == target:
                out.append(ids)
    return out


def branch_lp(data, r, covers, fs):
    """Finite branch using all assignment comparisons, for independent replay."""
    m, e = len(data), len(data[0])
    N = r * e + m * e + m
    ai = lambda i, j: i * e + j
    yi = lambda k, j: r * e + k * e + j
    ti = lambda k: r * e + m * e + k
    c = [Q(0)] * N
    for k in range(m):
        c[ti(k)] = Q(1)
    Aub, bub, Aeq, beq = [], [], [], []

    def difference(k, f, g):
        v = [Q(0)] * N
        for i in range(r):
            v[ai(i, f[i])] += 1
            v[ai(i, g[i])] -= 1
            v[yi(k, f[i])] -= 1
            v[yi(k, g[i])] += 1
        return v

    for k in range(m):
        f0 = fs[covers[k][0]]
        for f in fs:
            Aub.append(difference(k, f, f0)); bub.append(Q(0))
        for a in covers[k][1:]:
            Aeq.append(difference(k, fs[a], f0)); beq.append(Q(0))
        for j in range(e):
            for l in range(e):
                v = [Q(0)] * N
                v[yi(k, j)] -= 1
                v[yi(k, l)] += 1
                v[ti(k)] -= 1
                Aub.append(v); bub.append(Q(data[k][l]) - Q(data[k][j]))
    return c, Aub, bub, Aeq, beq


def dot(a, b):
    return sum((x * y for x, y in zip(a, b)), Q(0))


def certify_lp(c, A, b, E, d):
    """Floating search, exact rational primal/dual acceptance; all variables free."""
    import numpy as np
    from scipy.optimize import linprog

    res = linprog(np.asarray(c, dtype=float), A_ub=np.asarray(A, dtype=float), b_ub=np.asarray(b, dtype=float),
                  A_eq=np.asarray(E, dtype=float) if E else None, b_eq=np.asarray(d, dtype=float) if E else None,
                  bounds=[(None, None)] * len(c), method="highs")
    if not res.success:
        raise RuntimeError(f"LP search did not return an optimum: {res.message}")
    cv = lambda xs: [Q(float(v)).limit_denominator(10**7) for v in xs]
    primal, dual, equality_dual = cv(res.x), cv(res.ineqlin.marginals), cv(res.eqlin.marginals)
    if not all(dot(a, primal) <= z for a, z in zip(A, b)):
        raise ArithmeticError("rational primal inequality replay failed")
    if not all(dot(a, primal) == z for a, z in zip(E, d)):
        raise ArithmeticError("rational primal equality replay failed")
    if not all(z <= 0 for z in dual):
        raise ArithmeticError("wrong rational dual sign")
    if not all(sum((dual[j] * A[j][i] for j in range(len(A))), Q(0)) +
               sum((equality_dual[j] * E[j][i] for j in range(len(E))), Q(0)) == c[i]
               for i in range(len(c))):
        raise ArithmeticError("rational dual stationarity failed")
    upper, lower = dot(c, primal), dot(b, dual) + dot(d, equality_dual)
    if upper != lower:
        raise ArithmeticError("rational primal-dual gap is nonzero")
    return upper, primal, dual, equality_dual


def solve_small(data, r, max_branches=25000):
    m, e = len(data), len(data[0])
    fs = matchings(r, e)
    covers = minimal_covers(fs, e)
    count = len(covers) ** m
    if count > max_branches:
        raise ValueError(f"{count} branches exceeds reference-solver cap {max_branches}")
    best = None
    histogram = {}
    for index, selected in enumerate(product(covers, repeat=m)):
        value, point, dual, eqdual = certify_lp(*branch_lp(data, r, selected, fs))
        histogram[str(value)] = histogram.get(str(value), 0) + 1
        if best is None or value < best[0]:
            best = value, point, selected
    value, point, selected = best
    A = [point[i * e:(i + 1) * e] for i in range(r)]
    y = [point[r * e + k * e:r * e + (k + 1) * e] for k in range(m)]
    assert all(circuit_condition(A, v) for v in y)
    assert sum(distance(x, v) for x, v in zip(data, y)) == value
    return {"rank": r, "dimension": e, "sample_size": m,
            "assignments": len(fs), "minimal_covers": len(covers), "certified_branches": count,
            "optimum": str(value), "histogram": histogram,
            "presentation": [[str(v) for v in row] for row in A],
            "fitted_points": [[str(v) for v in row] for row in y],
            "covering_assignments": [[list(fs[a]) for a in family] for family in selected],
            "verification": "Every branch accepted only after exact Fraction primal/dual replay."}


def main():
    p = argparse.ArgumentParser()
    p.add_argument("data", type=Path, help="JSON list of integer coordinate lists")
    p.add_argument("--rank", type=int, required=True)
    p.add_argument("--lp", type=Path)
    p.add_argument("--solve-small", action="store_true")
    p.add_argument("--max-branches", type=int, default=25000)
    args = p.parse_args()
    data = json.loads(args.data.read_text())
    if args.lp:
        args.lp.write_text(indicator_lp(data, args.rank))
    if args.solve_small:
        print(json.dumps(solve_small(data, args.rank, args.max_branches), indent=2))
    if not args.lp and not args.solve_small:
        p.error("choose --lp or --solve-small")


if __name__ == "__main__":
    main()
