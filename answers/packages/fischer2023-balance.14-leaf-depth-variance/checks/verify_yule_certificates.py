#!/usr/bin/env python3
"""Check the literal Lean Yule certificates by exact polynomial algebra.

Optional research check: requires Sympy. The evaluator and independent shape
checker use only the standard library. No Lean process is invoked here.
"""
from pathlib import Path
import json
import re
import sympy as s

ROOT = Path(__file__).resolve().parents[1]
SOURCE = (ROOT / "lean/LeafVariance/YuleCertificates.lean").read_text()
N, S, Q, R, T, d = s.symbols("N S Q R T d")
X = (N, S, Q, R, T)
W = N * Q - S**2
A = N * T - 4 * S * R + 3 * Q**2
B = N**2 * R - 3 * N * S * Q + 2 * S**3


def source_polynomial(index):
    match = re.search(r"def cert" + str(index) + r" \(x : Stats\) : ℚ :=\s*(.*?)\n\ndef", SOURCE, re.S)
    if match is None:
        raise AssertionError(f"missing literal certificate {index}")
    expr = re.sub(r"\(x ([0-4])\)", lambda m: str(X[int(m[1])]), match[1])
    expr = expr.replace(": ℚ", "").replace("^", "**")
    return s.sympify(expr, locals={str(x): x for x in X})


def generator(poly):
    delta = {X[j]: X[j] + 2 * (d + 1)**j - d**j for j in range(5)}
    increment = s.Poly(s.expand(poly.subs(delta, simultaneous=True) - poly), d)
    assert increment.degree() <= 4
    return s.expand(sum(c * X[e[0]] for e, c in increment.terms()))


cert = {i: source_polynomial(i) for i in (11, 21, 22, 23, 31, 32, 33, 41, 42, 43, 51, 52, 53)}
chains = ((1, (11,)), (2, (21, 22, 23)), (3, (31, 32, 33)),
          (4, (41, 42, 43)), (1, (51,)), (2, (52, 53)))
for rate, chain in chains:
    for offset, index in enumerate(chain):
        successor = cert[chain[offset + 1]] if offset + 1 < len(chain) else 0
        assert s.expand(generator(cert[index]) - rate * cert[index] - successor) == 0, index
assert s.expand(W**2 - sum(cert[i] for i in (11, 21, 31, 41))) == 0
assert s.expand(W - cert[51] - cert[52]) == 0

paper = {
    11: -s.Rational(140, 3) * N,
    21: A - 8 * W - 114 * N**2 + 10 * N,
    22: 24 * W - 14 * N**2 - 110 * N,
    23: 48 * N * (N + 1),
    31: -(N + 2) * A + 24 * (1 - N) * W - 8 * B - 70 * N**3 + 48 * N**2 - 38 * N,
    32: -24 * (N + 2) * W - 66 * N**3 - 150 * N**2 + 12 * N,
    33: -48 * N * (N + 1) * (N + 2),
    42: 4 * (N + 2) * (N + 3) * W - 8 * N * (3 * N + 7),
    43: 8 * N * (N + 1) * (N + 2) * (N + 3),
}
paper[41] = W**2 - paper[11] - paper[21] - paper[31]
for index, poly in paper.items():
    assert s.expand(poly - cert[index]) == 0, index

initial = {11: -s.Rational(140, 3), 21: -104, 22: -124, 23: 96,
           31: -60, 32: -204, 33: -288, 41: s.Rational(632, 3), 42: -80,
           43: 192, 51: 4, 52: -4, 53: 4}
for index, value in initial.items():
    assert cert[index].subs(dict(zip(X, (1, 0, 0, 0, 0)))) == value, index

print(json.dumps({"certificate_chains": 13, "decompositions": 2,
                  "paper_polynomial_matches": 10, "initial_values": 13,
                  "exact_identity_checks": 38, "sympy_version": s.__version__}, sort_keys=True))
