#!/usr/bin/env python3
"""Exact Prony stage of the population-law reconstruction.

Input consists of exact equally spaced density values within one known epoch.
An observation is a rational density sample, represented as a fraction or decimal.
SymPy is used for exact linear algebra and polynomial root extraction.
"""
from __future__ import annotations

import argparse
import json
from fractions import Fraction
from typing import Sequence

import sympy as sp


def rational(value):
    """Read exact numbers without evaluating input as Python expressions."""
    if isinstance(value, sp.Rational):
        return value
    if not isinstance(value, (str, int, Fraction)) or isinstance(value, bool):
        raise ValueError("Expected an exact rational value")
    number = Fraction(value)
    return sp.Rational(number.numerator, number.denominator)


def recover_spectrum(values: Sequence, max_components: int | None = None):
    """Return positive (geometric node, coefficient) pairs from exact moments.

    With at most W distinct positive nodes and positive coefficients, 2W+1
    supplied values are sufficient. The returned geometric node x encodes
    the rate as -log(x)/spacing. Coefficients refer to the first sample time.
    """
    y = [rational(v) for v in values]
    W = max_components if max_components is not None else (len(y)-1)//2
    if W < 1 or len(y) < 2*W+1:
        raise ValueError("Need at least 2W+1 exact values for W >= 1")
    z = sp.Symbol("z")
    for m in range(1, W+1):
        H = sp.Matrix(m, m, lambda i,j: y[i+j])
        if H.det() == 0:
            continue
        c = H.inv()*sp.Matrix([-y[m+i] for i in range(m)])
        if any(sp.simplify(y[k+m] + sum(c[j]*y[k+j] for j in range(m))) != 0
               for k in range(len(y)-m)):
            continue
        polynomial = sp.Poly(z**m + sum(c[j]*z**j for j in range(m)), z)
        roots = polynomial.all_roots()
        if len(set(roots)) != m or any(not (root.is_real and root > 0 and root < 1)
                                      for root in roots):
            raise ValueError("Recovered roots are not distinct in (0,1)")
        V = sp.Matrix(m,m,lambda i,j: roots[j]**i)
        weights = list(V.inv()*sp.Matrix(y[:m]))
        if any(w <= 0 for w in weights):
            raise ValueError("Recovered weights are not strictly positive")
        result = sorted(zip(roots,weights),key=lambda rw: float(rw[0]))
        assert all(sp.simplify(sum(w*x**k for x,w in result)-value)==0
                   for k,value in enumerate(y))
        return result
    raise ValueError("Values have no admissible positive spectrum within the bound")


def decode_pair_ratios(u, v):
    u, v = rational(u), rational(v)
    gamma = (1+u-v)/2
    if not 0 < gamma < 1:
        raise ValueError("The diagonal ratios imply degenerate inheritance")
    rho = 1-(1-u-v)/(2*gamma*(1-gamma))
    if not 0 <= rho <= 1:
        raise ValueError("The ratios are outside the nonnegative-correlation model")
    return gamma,sp.factor(rho)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("values",nargs="*",help="exact rational density values")
    parser.add_argument("--bound",type=int)
    args=parser.parse_args()
    values=args.values or ["5", "11/6", "25/36", "59/216", "145/1296"]
    result=recover_spectrum(values,args.bound)
    print(json.dumps({"spectrum":[{"node":str(x),"coefficient":str(w)} for x,w in result],
                      "scope":"Exact density values in one known epoch"},indent=2))


if __name__ == "__main__":
    main()
