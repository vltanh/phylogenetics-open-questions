#!/usr/bin/env python3
"""Exact rational ambiguity certificates for the two-taxon DNA model.

This is independently checked reference code, not extracted Lean code.
The returned alternative preserves the actual 4-by-4 leaf probability table.
"""
from __future__ import annotations

import argparse
import json
from fractions import Fraction as F
from itertools import permutations
from pathlib import Path

C = (3, 2, 1, 0)
SWAPS = (
    ("A=T", (3, 1, 2, 0)),
    ("C=G", (0, 2, 1, 3)),
    ("A/T=C/G", (1, 0, 3, 2)),
    ("A/T=G/C", (2, 3, 0, 1)),
)


def determinant(a):
    a = [list(row) for row in a]
    n, ans = len(a), F(1)
    for j in range(n):
        pivot = next((i for i in range(j, n) if a[i][j]), None)
        if pivot is None:
            return F(0)
        if pivot != j:
            a[j], a[pivot] = a[pivot], a[j]
            ans = -ans
        d = a[j][j]
        ans *= d
        for i in range(j + 1, n):
            f = a[i][j] / d
            for k in range(j + 1, n):
                a[i][k] -= f * a[j][k]
    return ans


def validate(p, a, b):
    if len(p) != 4 or any(x <= 0 for x in p) or sum(p) != 1:
        raise ValueError("root must contain four strictly positive rationals summing to one")
    for name, mat in (("left", a), ("right", b)):
        if len(mat) != 4 or any(len(row) != 4 for row in mat):
            raise ValueError(f"{name} must be 4-by-4")
        if any(x <= 0 for row in mat for x in row) or any(sum(row) != 1 for row in mat):
            raise ValueError(f"{name} must have strictly positive stochastic rows")
        if any(mat[C[i]][C[j]] != mat[i][j] for i in range(4) for j in range(4)):
            raise ValueError(f"{name} is not strand-symmetric in A,C,G,T order")
        if determinant(mat) == 0:
            raise ValueError(f"{name} is singular")


def compatible(p, sigma):
    return all(p[i] * p[C[sigma[i]]] == p[sigma[i]] * p[C[i]] for i in range(4))


def observation(p, a, b):
    return [[sum(p[i] * a[i][j] * b[i][k] for i in range(4))
             for k in range(4)] for j in range(4)]


def perturb(p, a, b, sigma, t):
    d = 1 - 2 * t
    if not d:
        raise ValueError("the mixing map is singular at t=1/2")
    num = [(1 - t) * p[i] - t * p[sigma[i]] for i in range(4)]
    if any(x == 0 for x in num):
        raise ValueError("a transformed root numerator vanishes")
    q = [x / d for x in num]
    aa = [[(1 - t) * a[i][j] + t * a[sigma[i]][j] for j in range(4)] for i in range(4)]
    bb = [[((1 - t) * p[i] * b[i][j] - t * p[sigma[i]] * b[sigma[i]][j]) / num[i]
           for j in range(4)] for i in range(4)]
    return q, aa, bb


def relabelled(m, n):
    p, a, b = m
    q, aa, bb = n
    return any(all(p[i] == q[r[i]] and a[i] == aa[r[i]] and b[i] == bb[r[i]] for i in range(4))
               for r in permutations(range(4)))


def certificate(p, a, b, t=None):
    validate(p, a, b)
    choice = next(((label, sigma) for label, sigma in SWAPS if compatible(p, sigma)), None)
    if choice is None:
        return {"status": "separated-root-ratios", "certificate": None,
                "note": "No exceptional-fibre certificate applies. This program does not implement parameter recovery."}
    label, sigma = choice
    m = min([*p, *(p[i] * b[i][j] for i in range(4) for j in range(4))])
    epsilon = min(F(1, 4), m / 4)
    t = epsilon / 2 if t is None else F(t)
    if not (0 < t < epsilon):
        raise ValueError(f"t must lie strictly between 0 and the certified endpoint {epsilon}")
    q, aa, bb = perturb(p, a, b, sigma, t)
    validate(q, aa, bb)
    old = observation(p, a, b)
    new = observation(q, aa, bb)
    if old != new or relabelled((p, a, b), (q, aa, bb)):
        raise ArithmeticError("exact certificate verification failed")
    return {"status": "certified-nonidentifiable", "collision": label, "permutation": sigma,
            "lower_bound": m, "parameter_interval": [F(0), epsilon], "endpoints_included": False,
            "t": t, "alternative": {"root": q, "left": aa, "right": bb},
            "joint_probability": old, "residual": [[F(0)] * 4 for _ in range(4)],
            "equivalent_under_any_hidden_state_permutation": False}


def encode(x):
    if isinstance(x, F):
        return str(x)
    raise TypeError(type(x).__name__)


def load_model(path):
    obj = json.loads(Path(path).read_text())
    return ([F(x) for x in obj["root"]],
            [[F(x) for x in row] for row in obj["left"]],
            [[F(x) for x in row] for row in obj["right"]])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", help="JSON with rational root, left, and right; state order A,C,G,T")
    parser.add_argument("--t", help="optional exact rational perturbation parameter")
    parser.add_argument("--output", help="write certificate JSON to this file")
    args = parser.parse_args()
    ans = certificate(*load_model(args.input), t=args.t)
    text = json.dumps(ans, default=encode, indent=2) + "\n"
    if args.output:
        Path(args.output).write_text(text)
    else:
        print(text, end="")


if __name__ == "__main__":
    main()
