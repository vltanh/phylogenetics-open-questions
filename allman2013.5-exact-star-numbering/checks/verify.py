#!/usr/bin/env python3
"""Independent exact checks, including literal trees, UPGMA and source coefficients.

These checks are not Lean elaboration, a kernel audit, or a Comparator execution.
"""
import ast
import json
import re
from itertools import permutations
from pathlib import Path
from fractions import Fraction as Q
from star import (TREES, PAIRS, DEPTHS, join, depth, ancestral_law, target_mass, upgma,
                  profile_distance, gene_law, accuracy, mixture_accuracy, mixture_output)

ROOT = Path(__file__).resolve().parent.parent


class Poly:
    def __init__(self, value=0):
        self.c = dict(value) if isinstance(value, dict) else ({(0, 0): Q(value)} if value else {})
        self.c = {m: Q(v) for m, v in self.c.items() if v}

    def __add__(self, other):
        other = other if isinstance(other, Poly) else Poly(other)
        out = self.c.copy()
        for m, v in other.c.items():
            out[m] = out.get(m, 0) + v
        return Poly(out)

    __radd__ = __add__

    def __neg__(self):
        return Poly({m: -v for m, v in self.c.items()})

    def __sub__(self, other):
        return self + -(other if isinstance(other, Poly) else Poly(other))

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        other = other if isinstance(other, Poly) else Poly(other)
        out = {}
        for (a, b), p in self.c.items():
            for (c, d), q in other.c.items():
                out[a+c, b+d] = out.get((a+c, b+d), 0) + p*q
        return Poly(out)

    __rmul__ = __mul__

    def __truediv__(self, other):
        if isinstance(other, Poly):
            assert set(other.c) == {(0, 0)}
            other = other.c[0, 0]
        return self * (1 / Q(other))

    def __pow__(self, n):
        n = Q(n)
        assert n.denominator == 1 and n >= 0
        out = Poly(1)
        for _ in range(int(n)):
            out *= self
        return out

    def __eq__(self, other):
        return self.c == (other if isinstance(other, Poly) else Poly(other)).c

    def at(self, x, y):
        return sum(v*x**a*y**b for (a, b), v in self.c.items())


X, Y = Poly({(1, 0): 1}), Poly({(0, 1): 1})


def eval_ast(n):
    if isinstance(n, ast.Expression):
        return eval_ast(n.body)
    if isinstance(n, ast.Constant):
        return Q(n.value)
    if isinstance(n, ast.Name):
        return {"x": X, "y": Y}[n.id]
    if isinstance(n, ast.List):
        return [eval_ast(v) for v in n.elts]
    if isinstance(n, ast.UnaryOp) and isinstance(n.op, ast.USub):
        return -eval_ast(n.operand)
    if isinstance(n, ast.BinOp):
        a, b = eval_ast(n.left), eval_ast(n.right)
        if isinstance(n.op, ast.Add): return a + b
        if isinstance(n.op, ast.Sub): return a - b
        if isinstance(n.op, ast.Mult): return a * b
        if isinstance(n.op, ast.Div): return a / b
        if isinstance(n.op, ast.Pow): return a ** int(b)
    raise AssertionError(ast.dump(n))


def parse(expression):
    return eval_ast(ast.parse(expression.strip().replace("![", "[").replace("^", "**"), mode="eval"))


def event_polynomials(shape):
    out = {t: Poly() for t in TREES}

    def add(forest, mass):
        for tree, probability in ancestral_law(tuple(sorted(forest, key=repr))).items():
            out[tree] += mass * probability

    x, y = X, Y
    if shape == "caterpillar":
        add([join(join(0, 1), 2), 3], (1-x)*(1-y))
        add([join(0, 1), 2, 3], (1-x)*y)
        add([0, 1, 2, 3], x*y**3)
        for i, j in ((0, 1), (0, 2), (1, 2)):
            k = 3-i-j
            add([join(i, j), k, 3], x*(y-y**3)/2)
            add([join(join(i, j), k), 3], x*(2-3*y+y**3)/6)
    else:
        for a, p in [([join(0, 1)], 1-x), ([0, 1], x)]:
            for b, q in [([join(2, 3)], 1-y), ([2, 3], y)]:
                add(a+b, p*q)
    return [out[t] for t in TREES]


def source_vector(source, name, suffix):
    start = source.index("def " + name)
    tail = source[source.index(":=", start)+2:]
    end = tail.index(suffix)
    return parse(tail[:end])


def run():
    defs = (ROOT / "lean/ExactStar/Defs.lean").read_text()
    certs = (ROOT / "lean/ExactStar/Certificates.lean").read_text()
    C = source_vector(certs, "coefficientC", " r i j")
    B = source_vector(certs, "coefficientB", " r i j")
    rc = source_vector(defs, "riskC", " r\n")
    rb = source_vector(defs, "riskB", " r\n")
    pc = source_vector(defs, "caterpillarLaw", "\n\nnoncomputable def balancedLaw")
    pb = source_vector(defs, "balancedLaw", "\n\n/-- Exact success")
    assert pc == event_polynomials("caterpillar")
    assert pb == event_polynomials("balanced")
    assert sum(pc) == 1 and sum(pb) == 1
    saved = json.loads((ROOT / "checks/coefficients.json").read_text())
    assert C == [[[Q(v) for v in row] for row in r] for r in saved["caterpillar"]]
    assert B == [[[Q(v) for v in row] for row in r] for r in saved["balanced"]]
    fine = [Q(0), Q(1,8), Q(1,4), Q(7,24), Q(1,3), Q(5,12), Q(1,2),
            Q(7,12), Q(2,3), Q(17,24), Q(3,4), Q(7,8), Q(1)]
    coarse = [0, 1, 1, 1, 1, 1, 2, 3, 4, 5, 5, 5, 6]
    direct = 0
    for a, r in zip(fine, coarse):
        for i in range(15):
            for j in range(15):
                d = profile_distance((i, j), a)
                law = upgma(d)
                assert sum(law.values()) == 1 and min(law.values()) > 0
                assert target_mass(d) == law.get(TREES[0], 0) == C[r][i][j]
                assert target_mass(d, True) == law.get(TREES[12], 0) == B[r][i][j]
                direct += 1
    for r in range(7):
        assert sum(pc[i]*pc[j]*C[r][i][j] for i in range(15) for j in range(15)) == rc[r]
        assert sum(pb[i]*pb[j]*B[r][i][j] for i in range(15) for j in range(15)) == rb[r]
    x, y = X, Y
    gain = x*y/81*((1-x)*(y**3-3*y**2+3)+y*(1-y)*(6-x*(y**3+y**2-y+3)))
    assert rc[1]/3 + 2*rc[5]/3-rc[2] == gain
    assert rb[1]/3 + 2*rb[5]/3-rb[2] == 0
    assert rc[5]-rc[1] == x*y/162*(36+18*y-36*y**2-x*(36+9*y-24*y**2-2*y**5))
    assert rb[5]-rb[0] == 2*x*y/81*(17*x*y-18*x-18*y+18)
    assert rc[5]-rc[3] == x*y**2*(1-y)*(6-x*(y**3+y**2-y+3))/54
    assert rc[4] == (rc[3]+rc[5])/2
    assert (rc[1]+2*rc[3])/3-rc[2] == x*y*(1-x)*(y**3-3*y**2+3)/81
    assert rb[5]-rb[1] == 2*x*y*(6-5*x)*(6-5*y)/81
    assert rb[5]-rb[2] == 2*x*y*(6-5*x)*(6-5*y)/243
    risk_algebra = (ROOT / "lean/ExactStar/RiskAlgebra.lean").read_text()
    positive_rhs = re.findall(r"have hid : .*? = ([\s\S]*?) := by", risk_algebra)
    assert len(positive_rhs) == 3
    for rhs, expected in zip(positive_rhs, [rc[1]-rc[0], rc[5]-rc[6], (rb[0]+2*rb[5])/3-rb[6]]):
        assert parse(rhs) == expected
    expected_terms = {(0,5):Q(-2,3),(0,9):Q(-2,3),(0,13):Q(1,3),(0,14):Q(1,3),
                      (1,3):Q(2,3),(1,7):Q(2,3),(2,12):Q(-1,3),(6,12):Q(-1,3)}
    observed = {}
    for i in range(15):
        for j in range(i,15):
            g = (C[1][i][j]/3+2*C[5][i][j]/3-C[2][i][j])*(1 if i == j else 2)
            if g: observed[i,j] = g
            assert B[1][i][j]/3+2*B[5][i][j]/3 == B[2][i][j]
    assert observed == expected_terms
    roots = {Q(-c,s) for c in range(-4,5) for s in range(-4,5)
             if s and 0 < Q(-c,s) < 1}
    assert roots == {Q(1,4), Q(1,3), Q(1,2), Q(2,3), Q(3,4)}
    relabel_checks = 0
    for perm in permutations(range(4)):
        def relabel(t): return perm[t] if isinstance(t,int) else join(relabel(t[0]),relabel(t[1]))
        for t in TREES:
            for i,j in PAIRS:
                assert depth(t,i,j) == depth(relabel(t),perm[i],perm[j])
                relabel_checks += 1
    law = gene_law("balanced", Q(1,2), Q(1,2))
    boundary = mixture_accuracy(law, True, 3)-accuracy(law,Q(1,2),True,3)
    assert boundary == Q(-3619,93312)
    example = gene_law("caterpillar", Q(1,2),Q(1,2))
    assert mixture_accuracy(example)-accuracy(example,Q(1,2)) == Q(149,20736)
    output = mixture_output(TREES[0],TREES[13])
    assert sum(output.values()) == 1 and min(output.values()) > 0
    return {"literal_rooted_topologies":15, "recursive_UPGMA_profiles":direct,
            "target_probabilities_checked":2*direct, "symbolic_gene_probabilities":30,
            "symbolic_risk_polynomials":14, "positive_polynomial_certificates":3,
            "MRCA_relabelling_checks":relabel_checks, "sparse_gain_terms":8,
            "two_locus_gain_at_half":"149/20736", "three_locus_balanced_gap":str(boundary),
            "status":"exact rational and symbolic checks passed; Lean was not compiled"}


if __name__ == "__main__":
    print(json.dumps(run(),indent=2))
