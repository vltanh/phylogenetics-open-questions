#!/usr/bin/env python3
"""Exact tropical PCA fitting on cyclic ordered data; standard library only.

The Bellman implementation is O(k*n*n) rational arithmetic operations.
The independent small-instance verifier computes interval costs directly.
"""
from __future__ import annotations

import argparse
import json
from fractions import Fraction as Q
from pathlib import Path


def curve(t):
    t = Q(t)
    return (2*t, t, Q(0))


def projection(point, vertices):
    coeff = [min(a-b for a, b in zip(point, v)) for v in vertices]
    return tuple(max(c+v[j] for c, v in zip(coeff, vertices)) for j in range(len(point)))


def tropical_distance(a, b):
    differences = [x-y for x, y in zip(a, b)]
    return max(differences)-min(differences)


def residual(t, selected):
    return min(abs(t-s) for s in selected)+max(min(selected)-t, 0)+max(t-max(selected), 0)


def enclosing_triangle(points):
    """Any normalized x0<x1<0 sample; also valid with weak ordering."""
    if not points or any(len(x) != 3 or x[2] != 0 or not x[0] <= x[1] <= 0 for x in points):
        raise ValueError("Require nonempty normalized ordered three-coordinate data")
    a = min(x[0] for x in points)/2
    b = max(max(x[1], x[0]-x[1]) for x in points)
    vertices = [(2*a, 2*a-b, Q(0)), (2*b, b, Q(0)), (2*a, b, Q(0))]
    coefficients = [(Q(0), x[0]-2*b, x[1]-b) for x in points]
    for point, coeff in zip(points, coefficients):
        assert tuple(max(coeff[i]+vertices[i][j] for i in range(3)) for j in range(3)) == tuple(point)
    return vertices, coefficients


def expand_tree(x):
    return (x[0], x[1], x[1], x[2], x[2], x[2])


def normalize_input(parameters, weights=None):
    parameters = [Q(t) for t in parameters]
    if not parameters:
        raise ValueError("At least one observation is required")
    weights = [Q(1)]*len(parameters) if weights is None else [Q(w) for w in weights]
    if len(weights) != len(parameters) or any(w <= 0 for w in weights):
        raise ValueError("Weights must be positive and match the observations")
    aggregate = {}
    for t, w in zip(parameters, weights):
        aggregate[t] = aggregate.get(t, Q(0))+w
    x = sorted(aggregate)
    return x, [aggregate[t] for t in x]


def interval_costs(x, w):
    """O(n^2) preprocessing by prefix sums and monotone midpoint pointers."""
    n = len(x)
    pw, pwt = [Q(0)], [Q(0)]
    for t, wt in zip(x, w):
        pw.append(pw[-1]+wt)
        pwt.append(pwt[-1]+wt*t)
    left = [2*(x[j]*pw[j]-pwt[j]) for j in range(n)]
    right = [2*(pwt[n]-pwt[j+1]-x[j]*(pw[n]-pw[j+1])) for j in range(n)]
    gap = [[Q(0)]*n for _ in range(n)]
    pointer_moves = 0
    for i in range(n):
        mid = i
        for j in range(i+1, n):
            while mid+1 < j and 2*x[mid+1] <= x[i]+x[j]:
                mid += 1
                pointer_moves += 1
            gap[i][j] = (pwt[mid+1]-pwt[i+1]-x[i]*(pw[mid+1]-pw[i+1])
                         +x[j]*(pw[j]-pw[mid+1])-pwt[j]+pwt[mid+1])
    return left, right, gap, pointer_moves


def solve(parameters, k, weights=None):
    x, w = normalize_input(parameters, weights)
    n = len(x)
    if not 1 <= k <= n:
        raise ValueError("Require 1 <= k <= number of distinct observations")
    left, right, gap, pointer_moves = interval_costs(x, w)
    table = [[None]*n for _ in range(k+1)]
    predecessor = [[None]*n for _ in range(k+1)]
    table[1] = left[:]
    relaxations = 0
    for q in range(2, k+1):
        for j in range(q-1, n):
            choices = []
            for i in range(q-2, j):
                choices.append((table[q-1][i]+gap[i][j], i))
                relaxations += 1
            table[q][j], predecessor[q][j] = min(choices)
    optimum, last = min((table[k][j]+right[j], j) for j in range(k-1, n))
    selected, j = [], last
    for q in range(k, 0, -1):
        selected.append(j)
        j = predecessor[q][j]
    selected.reverse()
    vertices, _ = enclosing_triangle([curve(t-x[-1]-1) for t in x])
    # The translation t -> t-max(x)-1 makes all curve points strict tree data.
    return {
        "parameters": x, "weights": w, "k": k, "optimum": optimum,
        "selected_indices": selected, "last": last,
        "table": table, "predecessor": predecessor,
        "left": left, "right": right, "gap": gap,
        "midpoint_pointer_moves": pointer_moves, "relaxations": relaxations,
        "strict_tree_parameter_shift": -x[-1]-1,
        "zero_loss_tree_triangle": vertices,
    }


def verify_certificate(cert, direct_intervals=True):
    """Exact replay of every valid Bellman state and the final selected rows.

    This checks all predecessor inequalities and an attained equality, matching
    the Lean BellmanCertificate. It never accepts floating-point tolerances.
    """
    x, w = cert["parameters"], cert["weights"]
    n, k = len(x), cert["k"]
    assert n and all(x[i] < x[i+1] for i in range(n-1))
    assert len(w) == n and all(wt > 0 for wt in w)
    assert 1 <= k <= n
    if direct_intervals:
        left = [sum(2*wt*max(s-t, 0) for t, wt in zip(x, w)) for s in x]
        right = [sum(2*wt*max(t-s, 0) for t, wt in zip(x, w)) for s in x]
        gap = [[sum(wt*max(0, min(t-a, b-t)) for t, wt in zip(x, w))
                if a < b else Q(0) for b in x] for a in x]
    else:
        left, right, gap, _ = interval_costs(x, w)
    assert cert["left"] == left and cert["right"] == right and cert["gap"] == gap
    table, predecessor = cert["table"], cert["predecessor"]
    assert table[1] == left
    for q in range(2, k+1):
        for j in range(q-1, n):
            value = table[q][j]
            assert all(value <= table[q-1][i]+gap[i][j] for i in range(q-2, j))
            i = predecessor[q][j]
            assert q-2 <= i < j and value == table[q-1][i]+gap[i][j]
    value, last = cert["optimum"], cert["last"]
    assert k-1 <= last < n and value == table[k][last]+right[last]
    assert all(value <= table[k][j]+right[j] for j in range(k-1, n))
    selected = cert["selected_indices"]
    assert len(selected) == k and all(selected[i] < selected[i+1] for i in range(k-1))
    assert selected[-1] == last
    for q in range(k, 1, -1):
        assert predecessor[q][selected[q-1]] == selected[q-2]
    vertices = [curve(x[i]) for i in selected]
    replay = sum(wt*tropical_distance(curve(t), projection(curve(t), vertices)) for t, wt in zip(x, w))
    assert replay == value
    shifted = [curve(t+cert["strict_tree_parameter_shift"]) for t in x]
    assert all(tropical_distance(p, projection(p, cert["zero_loss_tree_triangle"])) == 0 for p in shifted)
    return True


def to_json(value):
    if isinstance(value, Q):
        return str(value)
    if isinstance(value, dict):
        return {k: to_json(v) for k, v in value.items()}
    if isinstance(value, (list, tuple)):
        return [to_json(v) for v in value]
    return value


def from_json(value):
    if isinstance(value, str):
        return Q(value)
    if isinstance(value, dict):
        return {k: from_json(v) for k, v in value.items()}
    if isinstance(value, list):
        return [from_json(v) for v in value]
    return value


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path, help="JSON with parameters, k, optional weights")
    parser.add_argument("--output", type=Path)
    parser.add_argument("--verify-certificate", action="store_true",
                        help="Treat input as a saved certificate and replay it exactly")
    args = parser.parse_args()
    data = json.loads(args.input.read_text())
    if args.verify_certificate:
        verify_certificate(from_json(data))
        print("Exact Bellman and original-projection replay: PASS")
        return
    cert = solve(data["parameters"], data["k"], data.get("weights"))
    verify_certificate(cert)
    output = json.dumps(to_json(cert), indent=2)+"\n"
    if args.output:
        args.output.write_text(output)
    else:
        print(output, end="")


if __name__ == "__main__":
    main()
