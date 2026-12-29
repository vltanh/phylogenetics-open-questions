#!/usr/bin/env python3
"""Quartet polynomials on ordered cycles and an exact singleton certificate.

No numerical optimizer, topology search, or statistical acceptance threshold.
The cycle order is [hybrid, path leaf 0, ..., path leaf n+2].
Input CF values must be integers or rational strings, never floating point.
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product
import json
from pathlib import Path


@dataclass
class Table:
    labels: tuple[str, ...]
    rows: dict[tuple[int, int, int, int], tuple[F, F, F]]

    @property
    def n(self):
        return len(self.labels) - 4

    def H(self, i, j, k):
        return self.rows[(0, i + 1, j + 1, k + 1)]

    def T(self, i, j, k, l):
        return self.rows[(i + 1, j + 1, k + 1, l + 1)]


def rational(x):
    if isinstance(x, bool) or not isinstance(x, (int, str)):
        raise ValueError("CF values must be integers or rational strings")
    return F(x)


def load_table(obj):
    labels = tuple(obj["cycle_order"])
    if len(labels) < 5 or any(not isinstance(x, str) for x in labels) or len(set(labels)) != len(labels):
        raise ValueError("cycle_order must contain at least five distinct string labels")
    idx = {x: i for i, x in enumerate(labels)}
    rows = {}
    for row in obj["quartets"]:
        q = tuple(idx[x] for x in row["taxa"])
        if len(q) != 4 or tuple(sorted(set(q))) != q:
            raise ValueError("quartet taxa must follow cycle_order and be distinct")
        if q in rows or len(row["cf"]) != 3:
            raise ValueError("duplicate quartet or CF triple with wrong length")
        rows[q] = tuple(rational(x) for x in row["cf"])
    if set(rows) != set(combinations(range(len(labels)), 4)):
        raise ValueError("exactly one row is required for every four-taxon subset")
    return Table(labels, rows)


def dump_table(T):
    return {"cycle_order": list(T.labels), "quartets": [
        {"taxa": [T.labels[i] for i in q], "cf": [str(x) for x in v]}
        for q, v in sorted(T.rows.items())]}


def forward(g, z):
    """Published NMSC map, conditional on the single hybrid lineage's parent."""
    g, z = F(g), list(map(F, z))
    m = len(z) + 1
    prod = {}
    for i in range(m):
        prod[i, i] = F(1)
        for j in range(i + 1, m):
            prod[i, j] = prod[i, j - 1] * z[j - 1]
    rows = {}
    for i, j, k in combinations(range(m), 3):
        u, v = prod[i, j], prod[j, k]
        rows[0, i + 1, j + 1, k + 1] = (
            g * (1 - 2 * u / 3) + (1 - g) * v / 3,
            g * u / 3 + (1 - g) * v / 3,
            g * u / 3 + (1 - g) * (1 - 2 * v / 3))
    for i, j, k, l in combinations(range(m), 4):
        u = prod[j, k]
        rows[i + 1, j + 1, k + 1, l + 1] = (1 - 2 * u / 3, u / 3, u / 3)
    return Table(tuple(["h"] + [f"x{i}" for i in range(m)]), rows)


def extracted(T):
    n, last = T.n, T.n + 2
    L = {(i, j): T.H(i, j, last)[0] - T.H(i, j, last)[1]
         for i, j in combinations(range(last), 2)}
    R = {(i, j): T.H(0, i, j)[2] - T.H(0, i, j)[1]
         for i, j in combinations(range(1, last + 1), 2)}
    ell = {i: L[i, i + 1] for i in range(n + 1)}
    rho = {i: R[i, i + 1] for i in range(1, n + 2)}
    gap = {i: ell[i] + rho[i] for i in range(1, n + 1)}
    return L, R, ell, rho, gap


def residuals(T):
    """Yield all explicit linear/quadratic equations, with diagnostic names."""
    n, last = T.n, T.n + 2
    L, R, ell, rho, gap = extracted(T)
    for i, j, k in combinations(range(last + 1), 3):
        a, b, c = T.H(i, j, k)
        yield ("hybrid_sum", i, j, k), a + b + c - 1
        yield ("hybrid_left", i, j, k), a - b - L[i, j]
        yield ("hybrid_right", i, j, k), c - b - R[j, k]
    for i, j, k, l in combinations(range(last + 1), 4):
        a, b, c = T.T(i, j, k, l)
        yield ("tree_sum", i, j, k, l), a + b + c - 1
        yield ("tree_equal", i, j, k, l), b - c
        yield ("tree_gap", i, j, k, l), 3 * b + L[j, k] + R[j, k] - 1
    for j in range(1, n + 1):
        for i in range(j):
            yield ("left_step", i, j), L[i, j + 1] - L[i, j] - ell[j] + L[i, j] * gap[j]
    for i in range(1, n + 1):
        for j in range(i + 2, last + 1):
            yield ("right_step", i, j), R[i, j] - R[i + 1, j] - rho[i] + R[i + 1, j] * gap[i]
    for i, j in combinations(range(1, n + 1), 2):
        yield ("ratio", i, j), ell[i] * rho[j] - ell[j] * rho[i]


def check(T):
    n = T.n
    L, R, ell, rho, gap = extracted(T)
    bad = [(name, str(x)) for name, x in residuals(T) if x]
    if bad:
        return {"accepted": False, "reason": "polynomial equations", "failures": bad}
    a, b = ell[0], rho[n + 1]
    if a < 0 or b < 0 or any(ell[i] < 0 or rho[i] < 0 or gap[i] >= 1 for i in gap):
        return {"accepted": False, "reason": "nonnegative contrasts or finite-length bound"}
    active = [i for i in gap if gap[i] > 0]
    if active:
        p = active[0]
        if ell[p] <= 0 or rho[p] <= 0 or gap[p] * a >= ell[p] or gap[p] * b >= rho[p]:
            return {"accepted": False, "reason": "inheritance or endpoint feasibility", "pivot": p}
        g = ell[p] / gap[p]
        branch = {"case": "identified", "pivot": p, "gamma": str(g)}
    else:
        if a + b >= 1:
            return {"accepted": False, "reason": "empty collapsed parameter fiber"}
        g = (a + 1 - b) / 2
        branch = {"case": "collapsed", "gamma_open_interval": [str(a), str(1 - b)],
                  "gamma": str(g), "gamma_choice": "midpoint witness"}
    z = [1 - a / g] + [1 - gap[i] for i in range(1, n + 1)] + [1 - b / (1 - g)]
    return {"accepted": True, **branch, "edge_survival": [str(x) for x in z],
            "observable_edges": [[T.labels[i + 1], T.labels[i + 2]] for i in range(n + 2)],
            "scope": "fixed cycle order, one lineage per cycle vertex, finite nonnegative path lengths"}



# Sparse polynomials use a sorted tuple of variable names per monomial.
def _add(a, b, scale=F(1)):
    out = dict(a)
    for key, value in b.items():
        v = out.get(key, 0) + scale * value
        if v:
            out[key] = v
        else:
            out.pop(key, None)
    return out


def _multiply(a, b):
    out = {}
    for u, x in a.items():
        for v, y in b.items():
            w = tuple(sorted(u + v))
            out[w] = out.get(w, 0) + x*y
    return {w: x for w, x in out.items() if x}


def quartet_polynomials(blocks):
    """Return a dictionary keyed by (quartet, split index) in leaf traversal order.

    Each block is a string label or a nested binary tuple. Block zero is
    below the hybrid. The path runs through the remaining blocks in order.
    """
    if len(blocks) < 5:
        raise ValueError("a cycle needs at least five blocks")
    leaves, edges = [], []

    def visit(t, name):
        if isinstance(t, str):
            leaves.append(t)
            return {t}
        if not isinstance(t, tuple) or len(t) != 2:
            raise ValueError("use labels or binary tuples for each clade")
        group = visit(t[0], name + "L") | visit(t[1], name + "R")
        edges.append((name, group))
        return group

    groups = [visit(t, "s" + str(i)) for i, t in enumerate(blocks)]
    if len(leaves) != len(set(leaves)):
        raise ValueError("duplicate leaf label")
    one = {(): F(1)}
    gamma = {("g",): F(1)}
    other = _add(one, gamma, -1)
    result = {}
    for q in combinations(leaves, 4):
        selected = set(q)
        hybrid = [v for v in q if v in groups[0]]

        def process(events, mass, out):
            for e, group in events:
                pairs = list(combinations(sorted(group & selected), 2))
                if not pairs:
                    continue
                survive = _multiply(mass, {(e,) * len(pairs): F(1)})
                resolved = _add(mass, survive, -1)
                for pair in pairs:
                    side = set(pair) if q[0] in pair else selected - set(pair)
                    k = q.index(next(x for x in side if x != q[0])) - 1
                    out[k] = _add(out[k], resolved, F(1, len(pairs)))
                mass = survive
            return mass

        answers = [{}, {}, {}]
        base = process(edges, one, answers)
        for choices in product((0, 1), repeat=len(hybrid)):
            left, right = set(), set()
            mass = base
            for taxon, side in zip(hybrid, choices):
                (left if side == 0 else right).add(taxon)
                mass = _multiply(mass, gamma if side == 0 else other)
            events = [("u", left), ("v", right)]
            active = left
            for i, block in enumerate(groups[1:-1]):
                active = active | block
                events.append(("z" + str(i), active))
            unresolved = process(events, mass, answers)
            for k in range(3):
                answers[k] = _add(answers[k], unresolved, F(1, 3))
        assert _add(answers[0], _add(answers[1], answers[2])) == one
        result.update({(q, k): a for k, a in enumerate(answers)})
    return result


def invariant_basis(polynomials, degree):
    """Yield sparse nullspace vectors on CF monomials through the given degree.

    The empty tuple is the constant. Each nonempty key is a tuple of
    observable keys in the order supplied by the input dictionary.
    """
    if not isinstance(degree, int) or degree < 0:
        raise ValueError("expected a nonnegative degree")
    pivots = {}
    for size in range(degree + 1):
        for term in combinations_with_replacement(polynomials, size):
            col, vector = {(): F(1)}, {term: F(1)}
            for obs in term:
                col = _multiply(col, polynomials[obs])
            while col:
                row = min(col)
                value = col[row]
                if row not in pivots:
                    pivots[row] = ({k: v/value for k, v in col.items()},
                                   {k: v/value for k, v in vector.items()})
                    break
                pivot, witness = pivots[row]
                col = _add(col, pivot, -value)
                vector = _add(vector, witness, -value)
            else:
                yield vector


def paired_contrasts(table, mismatches):
    """Yield (mixed difference, product) for a fixed hybrid pair.

    mismatches[i,j] is three times either cross-split probability.
    Path vertices use the indexing of Table.H and Table.T.
    """
    L, R, _, _, _ = extracted(table)
    for i, j, k, l in combinations(range(table.n + 3), 4):
        delta = (mismatches[i, k] + mismatches[j, l]
                 - mismatches[i, l] - mismatches[j, k])
        weight = L[i, j] * 3 * table.T(i, j, k, l)[1] * R[k, l]
        yield (i, j, k, l), delta, weight


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    args = parser.parse_args()
    try:
        T = load_table(json.loads(args.input.read_text()))
        result = check(T)
    except (KeyError, ValueError, TypeError, ZeroDivisionError) as exc:
        parser.error(str(exc))
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
