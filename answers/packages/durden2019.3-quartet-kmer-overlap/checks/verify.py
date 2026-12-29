"""Exact rational verification of the two-mer example."""

import re
from fractions import Fraction
from pathlib import Path

import sympy as S

ROOT = Path(__file__).resolve().parents[1]
DEFS = (ROOT / "lean/QuartetKmer/Defs.lean").read_text()


def entries(name, kind):
    source = re.search(
        r"def " + name + r" : " + kind + r" := (.*?)\n\n", DEFS, re.DOTALL
    )[1]
    values = re.findall(r"-?\d+(?:/\d+)?", source)
    assert not re.sub(r"[\d\-\s/!,()\[\]]", "", source), source
    return [Fraction(value) for value in values]


def matrix(name):
    return S.Matrix(6, 6, entries(name, "Mat"))


def vector(name):
    return S.Matrix(6, 1, entries(name, "E"))


p = S.symbols("a b c d h s")
a, b, c, d, h, s = p
pairs = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
base = dict(
    zip(
        p,
        [S.Rational(1, 5), S.Rational(2, 5), S.Rational(3, 5), S.Rational(4, 5), 0, 1],
    )
)


def signal(x):
    return 6 * x / (1 + s) + 9 * x * x / (1 + 2 * s)


def chart(cherries):
    return S.Matrix(
        [signal(p[i] * p[j] * (1 if (i, j) in cherries else 1 - h)) for i, j in pairs]
    )


f = chart({(0, 1), (2, 3)})
g = chart({(0, 3), (1, 2)})
J = matrix("jac12")
K = matrix("jac14")
assert f.subs(base) == g.subs(base)
assert f.jacobian(p).subs(base) == J
assert g.jacobian(p).subs(base) == K
for name, A in [("12", J), ("14", K)]:
    B = matrix("inv" + name)
    assert A * B == S.eye(6) and B * A == S.eye(6)
    assert A.det() != 0
v = vector("observationDirection")
u = vector("inward12")
w = vector("inward14")
assert J * u == v and K * w == v
assert u[4] == 1 and w[4] == S.Rational(1421, 3663)
assert u[4] > 0 and w[4] > 0
assert J.det() == -S.Rational(420860821248, 3814697265625)
assert K.det() == -S.Rational(1084879090944, 3814697265625)

# Scan authored sources outside the statement file.
for source in sorted((ROOT / "lean").rglob("*.lean")):
    if ".lake" in source.parts or source.name == "Challenge.lean":
        continue
    clean = re.sub(r"/\-.*?\-/", "", source.read_text(), flags=re.DOTALL)
    clean = re.sub(r"--[^\n]*", "", clean)
    assert not re.search(r"\b(sorry|admit|axiom)\b", clean), source
print(
    "Exact Jacobians, inverses, determinants, inward velocities and source scan passed."
)
