#!/usr/bin/env python3
"""An explicit reversible evaluator for Penn et al.'s exact recurrence.

Rows are indexed by the added leaf k=2,...,n-1; row k has length k.
The first, deterministic two-leaf choice is omitted.  No epsilon is added.
Fraction inputs give exact rational answers; float inputs give ordinary
floating-point answers.  Arithmetic complexity is O(n^3), storage O(n^2).

The derivative is of the polynomial recurrence extension (Eq. 8 in the
source), not of a different extension obtained by dropping normalization
from the finite probability law.  Both agree on the row simplices, hence
give the same tangent and normalized-parameter derivatives.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from math import isfinite
from typing import Sequence


@dataclass
class Counts:
    forward_pairs: int = 0
    reverse_pairs: int = 0
    row_entries: int = 0
    peak_pair_cells: int = 0


def _validate(rows: Sequence[Sequence], costs: Sequence[Sequence] | None = None):
    n = len(rows) + 2
    for k, row in enumerate(rows, 2):
        if len(row) != k:
            raise ValueError(f"Row for leaf {k} must have length {k}")
        if any(isinstance(x, float) and not isfinite(x) for x in row):
            raise ValueError("Weights must be finite")
        if any(x < 0 for x in row):
            raise ValueError("Weights must be nonnegative")
        mass = sum(row)
        if isinstance(mass, float):
            if abs(mass - 1.0) > 1e-12:
                raise ValueError("Each row must sum to one")
        elif mass != 1:
            raise ValueError("Each row must sum to one")
    if costs is not None and (len(costs) != n or any(len(r) != n for r in costs)):
        raise ValueError("Cost matrix must be n by n")
    if costs is not None and any(isinstance(x, float) and not isfinite(x)
                                 for row in costs for x in row):
        raise ValueError("Costs must be finite")
    return n


def _forward(rows, rooted, counts=None):
    """Upper-triangle columns E[j][i], i<j; no history tape."""
    # Fractions remain exact even when all row entries happen to be integers.
    seed = Fraction(1, 4) if rooted else Fraction(1, 2)
    E = [[], [seed]]
    for k, w in enumerate(rows, 2):
        fresh = [x * Fraction(1, 4) for x in w]
        for j in range(1, k):
            for i in range(j):
                old = E[j][i]
                fresh[i] += w[j] * old * Fraction(1, 2)
                fresh[j] += w[i] * old * Fraction(1, 2)
                E[j][i] = (1 - (w[i] + w[j]) * Fraction(1, 2)) * old
                if counts is not None:
                    counts.forward_pairs += 1
        E.append(fresh)
    return E


def expected_weights(rows, rooted=True, *, validate=True):
    """Return the expected BME weights, as a strict upper triangle."""
    if validate:
        _validate(rows)
    return _forward(rows, rooted)


def value_gradient(rows, costs, rooted=True, *, validate=True, counts=None):
    """Return F and every nontrivial row derivative in O(n^2) storage.

    F = sum_{i,j} costs[i][j] E[tree weight i,j].  Diagonal costs do not
    contribute.  Costs may be signed or asymmetric; no positivity is used.
    ``validate=False`` also permits non-stochastic inputs if every old-pair
    multiplier is nonzero, and then evaluates the recurrence extension.
    """
    n = _validate(rows, costs) if validate else len(rows) + 2
    E = _forward(rows, rooted, counts)
    adj = [[], *[[costs[i][j] + costs[j][i] for i in range(j)]
                 for j in range(1, n)]]
    value = sum(adj[j][i] * E[j][i]
                for j in range(1, n) for i in range(j))
    gradient = [None] * len(rows)
    if counts is not None:
        counts.peak_pair_cells = n * (n - 1)  # E and adj, excluding outputs
    for k in range(n - 1, 1, -1):
        w = rows[k - 2]
        c = adj[k]  # remains unchanged throughout this stage
        g = [x * Fraction(1, 4) for x in c]
        for j in range(1, k):
            for i in range(j):
                a = 1 - (w[i] + w[j]) * Fraction(1, 2)
                if a == 0:
                    raise ZeroDivisionError("A recurrence multiplier is zero")
                old = E[j][i] / a
                lam = adj[j][i]
                E[j][i] = old
                g[i] += old * (c[j] - lam) * Fraction(1, 2)
                g[j] += old * (c[i] - lam) * Fraction(1, 2)
                adj[j][i] = a * lam + (c[i] * w[j] + c[j] * w[i]) * Fraction(1, 2)
                if counts is not None:
                    counts.reverse_pairs += 1
        gradient[k - 2] = g
        if counts is not None:
            counts.row_entries += k
        E.pop()
        adj.pop()
    return value, gradient


def normalized_row_gradient(raw_row, row_gradient):
    """Derivative through w_i=x_i/sum(x), without excluding zero x_i."""
    if len(raw_row) != len(row_gradient):
        raise ValueError("Row and gradient lengths differ")
    total = sum(raw_row)
    if total <= 0:
        raise ValueError("A normalized row must have positive total mass")
    w = [x / total for x in raw_row]
    center = sum(x * g for x, g in zip(w, row_gradient))
    return [(g - center) / total for g in row_gradient]


def softmax_row_gradient(w, row_gradient):
    """Derivative through a row softmax; the Jacobian is never materialized."""
    if len(w) != len(row_gradient):
        raise ValueError("Row and gradient lengths differ")
    center = sum(x * g for x, g in zip(w, row_gradient))
    return [x * (g - center) for x, g in zip(w, row_gradient)]


def log_objective_gradient(value, gradient):
    """Return grad(log F) when F>0; leaves log evaluation to the caller."""
    if value <= 0:
        raise ValueError("The log objective requires F>0")
    return [[g / value for g in row] for row in gradient]


if __name__ == "__main__":
    W = [[Fraction(1, 3), Fraction(2, 3)],
         [Fraction(0), Fraction(1, 4), Fraction(3, 4)]]
    D = [[0, 2, 3, 5], [2, 0, 4, 2], [3, 4, 0, 1], [5, 2, 1, 0]]
    counts = Counts()
    f, g = value_gradient(W, D, counts=counts)
    print("F =", f)
    print("gradient =", [[str(x) for x in row] for row in g])
    print("work =", counts)
