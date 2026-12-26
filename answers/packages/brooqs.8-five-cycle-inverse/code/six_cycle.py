#!/usr/bin/env python3
"""Exact rational inverse for the prescribed positive six-component BROOQS model.

The F construction enumerates the 15 quartets independently of the contrast
formulas. Exact rational arithmetic uses SymPy.
"""
from functools import lru_cache
from itertools import combinations
import json
import sys
import sympy as sp

PAIRS = {"A": (0, 2), "B": (0, 3), "C": (0, 4), "D": (1, 3),
         "E": (1, 4), "J": (1, 5), "G": (2, 4), "H": (2, 5), "I": (3, 5)}

def positive(value):
    t = sp.simplify(value)
    if t.is_positive is None:
        raise ValueError(f"Cannot certify algebraic positivity of {t}")
    return bool(t.is_positive)

def from_quartets(g, x1, x2, x3, x4):
    """Literally sum all gene-tree CF categories on each of 15 quartets."""
    edge = [x1, x2, x3, x4]
    out = sp.zeros(6)
    for weight, pos in ((g, [1, 1, 2, 3, 4, 5]),
                        (1 - g, [5, 1, 2, 3, 4, 5])):
        for quad in combinations(range(6), 4):
            order = sorted(quad, key=lambda i: (pos[i], i))
            survival = sp.prod(edge[pos[order[1]] - 1:pos[order[2]] - 1])
            major = {frozenset(order[:2]), frozenset(order[2:])}
            for i, j in combinations(quad, 2):
                v = weight * (1 - 2 * survival / 3
                    if frozenset((i, j)) in major else survival / 3)
                out[i, j] += v
                out[j, i] += v
    return out.applyfunc(sp.factor)

@lru_cache(maxsize=1)
def symbolic_forward():
    pars = sp.symbols("g x1 x2 x3 x4")
    return pars, from_quartets(*pars)

def forward(g, x1, x2, x3, x4):
    symbols, expr = symbolic_forward()
    return expr.subs(dict(zip(symbols, (g, x1, x2, x3, x4))),
                     simultaneous=True)

def delta(F, i, j):
    return sp.factor(F[i, (j + 1) % 6] + F[(i + 1) % 6, j]
                     - F[i, j] - F[(i + 1) % 6, (j + 1) % 6])

def contrasts(F):
    return {name: delta(F, *indices) for name, indices in PAIRS.items()}

def formula(g, x1, x2, x3, x4):
    A = (1-g)*(1-x2)*(12+5*x3+3*x3*x4)/3
    B = 4*(1-g)*(1-x3)*(x2+x4+3)/3
    C = (1-g)*(1-x4)*(12+5*x3+3*x2*x3)/3
    D = g*x2*(1-x1)*(1-x3)/3
    E = sp.Integer(0)
    J = g*(1-x1)*(12+5*x2+3*x2*x3)/3
    G = (1-g)*x3*(1-x2)*(1-x4)/3
    H = 4*g*(1-x2)*(x1+x3+3)/3
    I = g*(1-x3)*(12+5*x2+3*x1*x2)/3
    return {k: sp.factor(v) for k,v in {"A":A,"B":B,"C":C,"D":D,"E":E,"J":J,"G":G,"H":H,"I":I}.items()}

def recover(F):
    """Recognize exact model membership in this orientation. At most one result."""
    F = sp.Matrix(F)
    if F.shape != (6, 6) or F != F.T or any(F[i, i] != 0 for i in range(6)):
        raise ValueError("Expected a symmetric 6x6 zero-diagonal matrix")
    if any(sp.simplify(sum(F.row(i)) - 10) != 0 for i in range(6)):
        return []
    c = contrasts(F)
    if c["E"] != 0 or any(not positive(c[k]) for k in "ABCDJGHI"):
        return []
    candidate = rational_candidate(c)
    if candidate is None:
        return []
    M = forward(*candidate)
    return [candidate] if M == F else []

def rational_candidate(c):
    """Solve the contrast equations using the sum of the inheritance weights."""
    A, C, D, J, G, I = (c[name] for name in "ACDJGI")
    if not all(z > 0 for z in (A,C,D,J,G,I)):
        return None
    left, k = 4*D/(I+3*D), 4*D/(J+3*D)
    right, l = 4*G/(A+3*G), 4*G/(C+3*G)
    if any(5*z >= 1 for z in (left,k,right,l)):
        return None
    L, R = D/(left*k), G/(right*l)
    a, b = L*(3-10*k+8*k*l)/(5*(1-2*l)), R*(3-10*l+8*l*k)/(5*(1-2*k))
    c1, d1 = 1-2*k, 1-2*l
    determinant = a*c1 + b*d1
    total = 1-2*(L*k+R*l)/5
    s = (c1*total + b*(k-l))/determinant
    t = (d1*total - a*(k-l))/determinant
    if not (0 < 5*s < 1 and 0 < 5*t < 1):
        return None
    u, v = 3*s/(1-2*s), 3*t/(1-2*t)
    g, h = L*s*(1-2*s), R*t*(1-2*t)
    x1, x4 = 1-left/s, 1-right/t
    if not (0 < x1 < 1 and 0 < x4 < 1 and g+h == 1):
        return None
    return g, x1, u, v, x4


def main():
    data = json.load(open(sys.argv[1])) if len(sys.argv) > 1 else json.load(sys.stdin)
    if "F" in data:
        matrix = sp.Matrix([[sp.Rational(str(x)) for x in row] for row in data["F"]])
    elif "parameters" in data:
        matrix = forward(*[sp.Rational(str(x)) for x in data["parameters"]])
    else:
        raise ValueError("Provide exact rational F entries or parameters")
    result = recover(matrix)
    print(json.dumps({
        "status": "valid" if len(result) == 1 else "outside_exact_positive_six_cycle_image",
        "solutions": [[str(x) for x in row] for row in result],
        "arithmetic": "exact rational"
    }, indent=2))

if __name__ == "__main__":
    main()
