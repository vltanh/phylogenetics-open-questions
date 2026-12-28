#!/usr/bin/env python3
"""Independently derive the two source blocks and scores using symbolic algebra."""
import json

import sympy as sp

t, s, u, v = sp.symbols("t s u v", positive=True)
x, y, z, w = sp.symbols("x y z w", real=True)

# Source equation (2), p=2, for tips (0,+sqrt(7)), (0,-sqrt(7)), (11,0).
energy = 2 * (x*x + y*y + 7) / t
energy += ((x-z)**2 + (y-w)**2) / (t*(s-1))
energy += ((z-11)**2 + w*w) / (t*s)
positions = sp.solve([sp.diff(energy, q) for q in (x, y, z, w)], (x, y, z, w))
h = 11 / (4*s-1)
assert positions == {x: h, y: 0, z: (22*s-11)/(4*s-1), w: 0}
profile_energy = sp.factor(energy.subs(positions))
assert sp.cancel(profile_energy - (14+242/(4*s-1))/t) == 0

a, b, i, c, new_t, new_T = sp.symbols("a b i c new_t new_T", real=True)
ls = (a-new_t)**2 + (b-new_t)**2 + (i-new_T+new_t)**2 + (c-new_T)**2
ages = sp.solve([sp.diff(ls, q) for q in (new_t, new_T)], (new_t, new_T))
assert ages == {new_t: (2*a+2*b-i+c)/5, new_T: (a+b+2*i+3*c)/5}
q = {a: h*h+7, b: h*h+7, i: 4*(s-1)**2*h*h, c: 4*s*s*h*h}
next_t = sp.cancel(ages[new_t].subs(q))
next_T = sp.cancel(ages[new_T].subs(q))
ratio = sp.cancel(next_T/next_t)
assert sp.cancel(ratio-(661*s*s-512*s+306)/(112*s*s+186*s+7)) == 0
assert sp.cancel(ratio-3-(s-3)*(325*s-95)/(112*s*s+186*s+7)) == 0

K = 14+242/(4*s-1)
valley = 4+4*sp.log(K/4)+sp.log(s-1)+sp.log(s)
polynomial = 112*s**3-596*s*s+640*s+57
assert sp.cancel(sp.diff(valley, s)-polynomial/(s*(s-1)*(14*s+57)*(4*s-1))) == 0
assert polynomial.subs(s, 3) == -363 and polynomial.subs(s, 4) == 249
assert sp.diff(polynomial, s).subs(s, 3) == 88

root_score = 1/u+1/v-2*(u+v)/(u*u+v*v)
assert sp.cancel(root_score-(u+v)*(u-v)**2/(u*v*(u*u+v*v))) == 0
assert sp.cancel(4-K.subs(s, 3)/sp.Rational(52, 5)) == sp.Rational(7, 13)
assert next_t.subs(s, 3) == sp.Rational(52, 5)
assert next_T.subs(s, 3) == sp.Rational(156, 5)

print(json.dumps({
    "status": "passed",
    "source_equations_independently_solved": ["spatial likelihood", "unweighted time least squares"],
    "symbolic_checks": ["spatial optimum", "profile energy", "time optimum", "ratio map",
                        "contraction factorization", "profile derivative", "peak bracket",
                        "positive polynomial derivative at three", "root score",
                        "nonstationary scaling score", "fixed ages"],
    "boundary": "These algebra checks corroborate the proof; they are not kernel certificates.",
}, indent=2))
