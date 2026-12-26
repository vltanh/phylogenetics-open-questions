#!/usr/bin/env python3
"""Independent child-state DP and symbolic audit of the four-leaf Fitch claim."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import product
import json
import sympy as sp

def literal_accuracy(r, q):
    p = (1 - q) / (r - 1)
    def trans(a, b):
        return q if a == b else p
    law = defaultdict(Q)
    for child, left, right in product(range(r), repeat=3):
        law[frozenset((left, right))] += (
            trans(0, child) * trans(child, left) * trans(child, right))
    assert sum(law.values()) == 1
    acc = Q(0)
    for left, lp in law.items():
        for right, rp in law.items():
            out = left & right or left | right
            if 0 in out:
                acc += lp * rp / len(out)
    return acc

def cubic(r, x):
    return (-2*(r-2)**2*x**3 + 6*(r-1)*(r-2)*x**2
            -r*(r-5)*x + 5*r-4)

def main():
    checks = 0
    for r in range(2, 9):
        for x in (Q(0), Q(1, 12), Q(1, 5), Q(1, 2), Q(7, 8), Q(1)):
            q = (1+(r-1)*x)/r
            leaf = (1+(r-1)*x*x)/r
            expected = leaf + (r-1)*x*x*(1-x)*cubic(r, x)/(3*r**3)
            assert literal_accuracy(r, q) == expected, (r, x)
            checks += 1
    r, x = sp.symbols('r x')
    q, p = (1+(r-1)*x)/r, (1-x)/r
    a = q**3+(r-1)*p**3
    b = p*q*q+q*p*p+(r-2)*p**3
    c = 2*b
    d = 2*(3*q*p*p+(r-3)*p**3)
    m = r-1
    # Exhaustive categories of two sets of cardinality at most two.
    acc = (a*a+m*a*b+2*m*a*c+m*(m-1)*a*d/3
           +2*m*(m-1)*b*c/3+m*(2*m-1)*c*c/2
           +m*(m-1)*(m-2)*c*d/4)
    assert sp.factor(a+m*b+m*c+m*(m-1)*d/2-1) == 0
    assert sp.factor(acc-(1+m*x*x)/r-m*x*x*(1-x)*cubic(r,x)/(3*r**3)) == 0
    h122 = cubic(122, x)
    assert sp.expand(h122-(84240*(x-sp.Rational(793,9360))**2
                           +sp.Rational(107,80)
                           +28800*x*x*(sp.Rational(1,10)-x))) == 0
    z = sp.symbols('z')
    assert sp.expand(h122.subs(x,z+sp.Rational(1,10))
                     -(21+2286*z+(78480-28800*z)*z*z)) == 0
    witness = sp.factor((acc-(1+m*x*x)/r).subs({r:123,x:sp.Rational(1,12)}))
    assert witness == -sp.Rational(210023,4167389316096)
    print(json.dumps({'literal_state_DP_cases': checks,
                      'symbolic_child_law_normalization': 'passed',
                      'symbolic_accuracy_factorization': 'passed',
                      'sharp_cutoff_positive_certificates': 'passed',
                      'exact_witness_deficit': str(-witness),
                      'status': 'passed'}, indent=2))

if __name__ == '__main__':
    main()
