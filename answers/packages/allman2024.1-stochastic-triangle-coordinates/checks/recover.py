#!/usr/bin/env python3
"""Exact stochastic three-cycle reconstruction from six rational coordinates.

The coordinates (a,b,c,d,e,f) are three times (alpha,beta,eta,delta,
epsilon,zeta) in Allman et al. (2024), Proposition 36(a).  This program
implements the polynomial feasibility characterization in the accompanying
Lean project.  It is a reference implementation; the Python root-isolation
algorithm and SymPy are not part of the Lean proof.

Usage:
    python checks/recover.py --coordinates 0.2 0.4 0.5 0.4 0.2 0.1
    python checks/recover.py --parameters 1/3 1/2 2/3 3/4 4/5 1 1
    python checks/recover.py --parameters 1/3 1/2 2/3 3/4 4/5 1 1 --orientations

Parameter order: gamma, x, l1, l2, l3, h1, h2. Decimal inputs are converted
to exact rational numbers, never to floating-point approximations.
Requires Python 3.10+ and SymPy 1.14 (tested).
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
import json
from typing import Sequence

import sympy as sp


R = sp.Symbol("r")
COORDINATES = ("a", "b", "c", "d", "e", "f")
PARAMETERS = ("gamma", "x", "l1", "l2", "l3", "h1", "h2")
POLYNOMIAL_NAMES = ("P", "rDelta-P", "H1", "rPU-DeltaH1", "H2", "PVDelta-rH2")
STRICT = (True, True, True, False, True, False)


def rational(value) -> sp.Rational:
    """Read a rational literal, rejecting symbols and non-finite values."""
    try:
        answer = sp.Rational(str(value))
    except (TypeError, ValueError, ZeroDivisionError) as error:
        raise ValueError(f"not a rational number: {value!r}") from error
    if not answer.is_Rational or not answer.is_finite:
        raise ValueError(f"not a finite rational number: {value!r}")
    return answer


def observe(parameters: Sequence) -> tuple:
    """The six source-paper polynomials; works with exact symbolic values."""
    if len(parameters) != 7:
        raise ValueError("seven parameters required")
    g, x, l1, l2, l3, h1, h2 = map(sp.sympify, parameters)
    return tuple(map(sp.factor, (
        l1*l2*(g*g*h1 + 2*g*(1-g) + (1-g)**2*h2*x),
        l1*(g*g*h1 + g*(1-g)*(3-x) + (1-g)**2*h2),
        l2*(g+(1-g)*x),
        l3*(1-g+g*x),
        l1*l3*(g*g*h1*x + 2*g*(1-g) + (1-g)**2*h2),
        x*l2*l3,
    )))


def stochastic(parameters: Sequence) -> bool:
    """Exact inequalities for rational parameters (no numerical tolerance)."""
    g, x, l1, l2, l3, h1, h2 = parameters
    return all(0 < z < 1 for z in (g, x, l1, l2, l3)) and all(
        0 < z <= 1 for z in (h1, h2))


def expressions(coordinates: Sequence):
    a, b, c, d, e, f = coordinates
    delta = c*d-f
    u = c*R+delta
    v = d+R
    w = u*v-f*R
    p = (a-b*c)*R*v+(e-b*d)*u
    h1 = (2*b*u-a*R)*v**2-2*e*u*v+e*f*R
    h2 = (2*b*v-e)*u**2-2*a*u*v*R+a*f*R**2
    polys = tuple(sp.Poly(z, R, domain=sp.QQ) for z in (
        p, R*delta-p, h1, R*p*u-delta*h1, h2, p*v*delta-R*h2))
    recovery = (
        u*R/w,
        f*R/(u*v),
        p/(R*delta),
        u/R,
        v,
        delta*h1/(R*p*u),
        R*h2/(p*v*delta),
    )
    return delta, polys, recovery


@dataclass
class Boundary:
    """An exact real root specified by its polynomial and isolating interval."""

    left: sp.Rational
    right: sp.Rational
    polynomial: sp.Poly | None = None
    vanishing: frozenset = frozenset()

    def exact(self):
        if self.left == self.right:
            return self.left
        # Use the square-free part so root counting and RootOf indexing agree
        # even when the original feasibility polynomial has repeated roots.
        polynomial = self.polynomial.sqf_part()
        index = int(polynomial.count_roots(-sp.oo, self.left))
        return sp.CRootOf(polynomial.as_expr(), R, index)

    def encoded(self):
        if self.left == self.right:
            return {"rational": str(self.left)}
        return {
            "polynomial": str(self.polynomial.as_expr()),
            "isolating_interval": [str(self.left), str(self.right)],
        }


@dataclass
class Piece:
    """One open cell or one included root point in the feasible fibre."""

    left: Boundary
    right: Boundary
    sample: sp.Expr
    point: bool = False

    def encoded(self):
        if self.point:
            return {"kind": "point", "at": self.left.encoded()}
        return {"kind": "open_interval", "left": self.left.encoded(),
                "right": self.right.encoded(), "rational_sample": str(self.sample)}


@dataclass
class Fibre:
    coordinates: tuple
    pieces: list[Piece]
    reason: str
    root_count: int = 0
    cell_count: int = 0

    @property
    def feasible(self) -> bool:
        return bool(self.pieces)

    def witness(self):
        """Prefer a rational witness; isolated feasible points may be algebraic."""
        if not self.pieces:
            return None
        piece = next((p for p in self.pieces if not p.point), self.pieces[0])
        _, _, formulas = expressions(self.coordinates)
        r = piece.sample
        parameters = tuple(sp.cancel(z.subs(R, r)) for z in formulas)
        return r, parameters

    def encoded(self):
        result = {
            "coordinates": dict(zip(COORDINATES, map(str, self.coordinates))),
            "feasible": self.feasible,
            "reason": self.reason,
            "interior_roots": self.root_count,
            "open_cells": self.cell_count,
            "fibre": [p.encoded() for p in self.pieces],
        }
        witness = self.witness()
        if witness is not None:
            r, p = witness
            result["witness"] = {
                "r": str(r),
                "parameters": dict(zip(PARAMETERS, map(str, p))),
            }
        return result


def _acceptable(signs) -> bool:
    return all(s > 0 if strict else s >= 0 for s, strict in zip(signs, STRICT))


def solve(coordinates: Sequence) -> Fibre:
    """Return the complete fibre, using exact simultaneous real-root isolation.

    Isolate the union of roots of six polynomials and the two open interval
    endpoints. On every resulting open cell, all six signs are constant.
    A separate check at every root preserves the weak h1<=1 and h2<=1 bounds.
    There are at most 18 distinct interior roots, 19 open cells, and 37 tests.
    This is an algebraic count, not a bound on bit complexity.
    """
    if len(coordinates) != 6:
        raise ValueError("six scaled concordance-factor coordinates required")
    o = tuple(map(rational, coordinates))
    _, _, c, d, _, f = o
    delta, polys, _ = expressions(o)
    if not (0 < c < 1 and 0 < d < 1 and f > 0 and delta > 0):
        return Fibre(o, [], "The coordinate prerequisites fail.")
    lower, upper = delta/(1-c), 1-d
    if lower >= upper:
        return Fibre(o, [], "The open parameter interval is empty.")
    for poly, strict in zip(polys, STRICT):
        if poly.degree() <= 0:
            z = poly.eval(0)
            if z < 0 or (strict and z == 0):
                return Fibre(o, [], "A constant polynomial violates a required sign.")

    # Including endpoints as roots forces isolation of every relevant cell,
    # even when a root is arbitrarily close to a physical boundary.
    augmented = list(polys) + [sp.Poly(R-lower, R), sp.Poly(R-upper, R)]
    intervals = sp.intervals([q.as_expr() for q in augmented],
                            eps=sp.Rational(1, 10**12), strict=True)
    roots = []
    for (lo, hi), vanishing in intervals:
        if 6 in vanishing or 7 in vanishing:
            continue
        if hi <= lower or lo >= upper:
            continue
        poly = augmented[next(iter(vanishing))]
        # A strict isolator lies wholly between endpoint roots.
        if not (lower < lo and hi < upper):
            raise ArithmeticError("root isolation did not separate the physical endpoints")
        roots.append(Boundary(lo, hi, poly, frozenset(vanishing)))

    edges = [Boundary(lower, lower)] + roots + [Boundary(upper, upper)]
    pieces = []
    for left, right in zip(edges, edges[1:]):
        sample = (left.right+right.left)/2
        if not (lower < sample < upper):
            raise ArithmeticError("failed to select an interior cell sample")
        if not (left.right <= right.left):
            raise ArithmeticError("simultaneous isolating intervals overlap")
        if _acceptable([sp.sign(q.eval(sample)) for q in polys]):
            pieces.append(Piece(left, right, sample))
    for boundary in roots:
        sample = (boundary.left+boundary.right)/2
        signs = [0 if i in boundary.vanishing else sp.sign(q.eval(sample))
                 for i, q in enumerate(polys)]
        if _acceptable(signs):
            pieces.append(Piece(boundary, boundary, boundary.exact(), point=True))
    pieces.sort(key=lambda p: (p.left.left, not p.point))
    reason = "Exact stochastic fibre found." if pieces else "No cell or root point is feasible."
    return Fibre(o, pieces, reason, len(roots), len(roots)+1)


def orientation_fibres(coordinates: Sequence):
    """Test the three hybrid-cherry placements by cyclic taxon relabelling.

    These are feasibility tests for this specified central-three-cycle model,
    not an identifiability test against arbitrary network topologies.
    """
    a, b, c, d, e, f = coordinates
    return {"a": solve((a, b, c, d, e, f)),
            "b": solve((f, c, d, b, a, e)),
            "c": solve((e, d, b, c, f, a))}


def main():
    parser = argparse.ArgumentParser(description=__doc__,
        formatter_class=argparse.RawDescriptionHelpFormatter)
    data = parser.add_mutually_exclusive_group(required=True)
    data.add_argument("--coordinates", nargs=6, metavar="Q")
    data.add_argument("--parameters", nargs=7, metavar="P")
    parser.add_argument("--orientations", action="store_true")
    args = parser.parse_args()
    if args.parameters:
        p = tuple(map(rational, args.parameters))
        if not stochastic(p):
            parser.error("parameters are outside the stated stochastic domain")
        o = observe(p)
    else:
        o = tuple(map(rational, args.coordinates))
    if args.orientations:
        result = {label: fibre.encoded() for label, fibre in orientation_fibres(o).items()}
    else:
        result = solve(o).encoded()
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
