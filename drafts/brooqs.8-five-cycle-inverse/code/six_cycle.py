#!/usr/bin/env python3
"""Exact quadratic inverse for the prescribed positive six-component BROOQS model.

The F construction enumerates the 15 quartets independently of the contrast
formulas. Exact rational/quadratic-algebraic arithmetic uses SymPy.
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
    """Recognize exact model membership in this orientation; at most one result."""
    F = sp.Matrix(F)
    if F.shape != (6, 6) or F != F.T or any(F[i, i] != 0 for i in range(6)):
        raise ValueError("Expected a symmetric 6x6 zero-diagonal matrix")
    if any(sp.simplify(sum(F.row(i)) - 10) != 0 for i in range(6)):
        return []
    c = contrasts(F)
    if c["E"] != 0 or any(not positive(c[k]) for k in "ABCDJGHI"):
        return []
    R, S = c["J"] / c["D"], c["C"] / c["G"]
    aa = sp.factor((R + 3)*(S + 3))
    bb = sp.factor(12*(R + S + 6) - (R - 5)*(S - 5))
    disc = sp.factor(bb*bb - 576*aa)
    if disc.is_negative:
        return []
    if disc.is_nonnegative is None:
        raise ValueError("Unable to certify discriminant sign")
    results = []
    for t in [(-bb + sp.sqrt(disc))/(2*aa), (-bb - sp.sqrt(disc))/(2*aa)]:
        u = sp.simplify(((R+3)*t+12)/(R-5))
        v = sp.simplify(((S+3)*t+12)/(S-5))
        if not all(positive(z) for z in (u, 1-u, v, 1-v)):
            continue
        x1 = sp.simplify((c["I"]/c["D"]-5-12/u)/(c["I"]/c["D"]+3))
        x4 = sp.simplify((c["A"]/c["G"]-5-12/v)/(c["A"]/c["G"]+3))
        if not all(positive(z) for z in (x1, 1-x1, x4, 1-x4)):
            continue
        g = sp.simplify(3*c["D"]/(u*(1-x1)*(1-v)))
        h = sp.simplify(3*c["G"]/(v*(1-u)*(1-x4)))
        if not positive(g) or not positive(1-g) or sp.simplify(g+h-1) != 0:
            continue
        candidate = (g, x1, u, v, x4)
        M = forward(*candidate)
        if all(sp.simplify(F[i,j]-M[i,j]) == 0
               for i in range(6) for j in range(i+1,6)):
            if not any(all(sp.simplify(a-b) == 0 for a,b in zip(candidate,old))
                       for old in results):
                results.append(candidate)
    return results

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
        "arithmetic": "exact rational and quadratic algebraic",
        "Lean_compiled": False
    }, indent=2))

if __name__ == "__main__":
    main()
