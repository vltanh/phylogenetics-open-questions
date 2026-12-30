"""Exact search on a forest of triangles with rational chart coordinates.

Use JSON strings for fractions. Edge endpoints name a cycle index and one
of A, B, C. The weight on a shared cut belongs to that edge only once.
Root isolation, algebraic-number arithmetic and this implementation are
outside the Lean proof.
"""

from __future__ import annotations

from dataclasses import dataclass
import json
from pathlib import Path
import sys

import sympy as sp
from z3 import RealVal
from z3.z3num import Numeral, RealVar, eval_sign_at, isolate_roots

from recover import R, expressions, rational

M = sp.Symbol("m")
PORTS = "ABC"


def fmt(x):
    return str(x.as_fraction()) if x.is_rational() else x.sexpr()


def val(p, r):
    """Horner evaluation of a rational polynomial at a real algebraic number."""
    y = Numeral(0)
    for z in p.all_coeffs():
        y = y*r + Numeral(str(z))
    return y


def interior(lo, hi):
    """Pick a rational strictly between algebraic numbers, allowing hi = infinity."""
    digits = 4
    while True:
        a = lo.upper(digits).as_fraction()
        if hi is None:
            return Numeral(str(a+1))
        b = hi.lower(digits).as_fraction()
        if a < b:
            return Numeral(str((a+b)/2))
        digits *= 2


class Sign:
    """Sign of a polynomial in r whose coefficients are affine in one bound."""

    def __init__(self, expr, bound=None, weak=False):
        if bound is not None and bound.is_rational():
            expr = expr.subs(M, sp.Rational(str(bound.as_fraction())))
        self.args = [bound] if expr.has(M) else []
        p = sp.Poly(expr, R, M, domain=sp.QQ)
        x = RealVar(len(self.args))
        y = RealVar(0)
        out = RealVal(0)
        for (a, b), coeff in p.terms():
            term = RealVal(str(coeff))
            if a:
                term *= x**a
            if b:
                term *= y**b
            out += term
        self.weak = weak
        self.constant = p.degree(R) <= 0
        self.expression = out
        self.const_sign = None
        if self.constant:
            self.const_sign = val(sp.Poly(expr, M), bound or Numeral(0)).sign()

    def roots(self):
        return [] if self.constant else isolate_roots(self.expression, self.args)

    def passes(self, r):
        sign = self.const_sign if self.constant else eval_sign_at(self.expression, self.args + [r])
        return sign > 0 or (self.weak and sign == 0)


@dataclass
class Quotient:
    numerator: sp.Poly
    denominator: sp.Poly

    @classmethod
    def of(cls, expr):
        a, b = sp.fraction(sp.cancel(expr))
        return cls(sp.Poly(a, R, domain=sp.QQ), sp.Poly(b, R, domain=sp.QQ))

    def at(self, r):
        if r is not None:
            return val(self.numerator, r) / val(self.denominator, r)
        # A feasible unbounded cell gives a finite limit by the gain bound.
        n, d = self.numerator, self.denominator
        if n.degree() > d.degree():
            raise ArithmeticError("unbounded gain on a feasible cell")
        return Numeral(0) if n.degree() < d.degree() else Numeral(str(n.LC()/d.LC()))

    def stationary(self):
        a, b = self.numerator, self.denominator
        return Sign((a.diff()*b-a*b.diff()).as_expr()).roots()


class Local:
    def __init__(self, shape):
        a, e, f = shape
        one = sp.Integer(1)
        self.shape = (a, e, f)
        d, polys, rational_map = expressions((a, one, one, one, e, f))
        # The physical stem bounds concern the joined weights.
        self.tests = [Sign(polys[j].as_expr(), weak=j in (3, 5)) for j in (0, 2, 3, 4, 5)]
        self.gains = {"A": (R*d, polys[0].as_expr()), "B": (R, R+d), "C": (one, one+R)}
        self.core = [Quotient.of(rational_map[i]) for i in (0, 1, 5, 6)]

    def require(self, port, weight, bound):
        a, b = self.gains[port]
        self.tests.append(Sign(a*M - b*weight, bound))

    def cells(self, extra=()):
        cuts = [r for t in self.tests for r in t.roots() if r > 0]
        cuts.extend(r for r in extra if r > 0)
        left = Numeral(0)
        for right in sorted(cuts) + [None]:
            if right is not None and right == left:
                continue
            inside = interior(left, right)
            if all(t.passes(inside) for t in self.tests):
                yield left, inside, right
            if right is not None and all(t.passes(right) for t in self.tests):
                yield right, right, right
            left = right

    def message(self, port):
        a, b = self.gains[port]
        gain = Quotient.of(a/b)
        ans = Numeral(0)
        for left, _, right in self.cells(gain.stationary()):
            ans = max(ans, gain.at(left), gain.at(right))
        return ans

    def gain(self, port, r):
        a, b = self.gains[port]
        return Quotient.of(a/b).at(r)

    def pick(self):
        algebraic = None
        for _, r, _ in self.cells():
            if r.is_rational():
                return r
            algebraic = r
        return algebraic


def parse(data):
    """Read a forest with a weight on every singly or doubly incident edge."""
    if not isinstance(data, dict) or set(data) != {"shapes", "edges"}:
        raise ValueError("expected shapes and edges")
    shapes = [tuple(map(rational, s)) for s in data["shapes"]]
    if not shapes or any(len(s) != 3 for s in shapes):
        raise ValueError("each triangle needs ratios ab, ac, bc")
    available = {(i, t) for i in range(len(shapes)) for t in PORTS}
    edges = []
    for entry in data["edges"]:
        if len(entry) not in (2, 3):
            raise ValueError("an edge is [weight, first] or [weight, first, second]")
        endpoints = []
        for i, t in entry[1:]:
            if type(i) is not int or (i, t) not in available:
                raise ValueError("unknown or repeated port")
            available.remove((i, t))
            endpoints.append((i, t))
        edges.append((rational(entry[0]), endpoints))
    if available:
        raise ValueError("unassigned port")
    return shapes, edges


def root_forest(n, edges):
    links = [[] for _ in range(n)]
    singles = []
    for k, (w, ends) in enumerate(edges):
        if len(ends) == 1:
            singles.append((*ends[0], w))
            continue
        (i, t), (j, u) = ends
        links[i].append((k, t, j, u, w))
        links[j].append((k, u, i, t, w))
    order, parent = [], {}
    for i in range(n):
        if i in parent:
            continue
        parent[i] = None
        stack = [(i, None)]
        while stack:
            v, incoming = stack.pop()
            order.append(v)
            for edge, t, j, u, w in links[v]:
                if edge == incoming:
                    continue
                if j in parent:
                    raise ValueError("the shared edges must form a forest")
                parent[j] = (u, v, t, w)
                stack.append((j, edge))
    return singles, order, parent


def solve(data):
    shapes, edges = parse(data)
    singles, order, parent = root_forest(len(shapes), edges)
    # For normalized data P=(a-1)r(1+r)+(e-1)(r+1-f). Its
    # identically zero case cannot pass the strict test P>0.
    if any(not 0 < f < 1 or a == e == 1 for a, e, f in shapes):
        return None
    if any(not 0 < w < sp.Rational(5, 4)**len(ends) for w, ends in edges):
        return None
    nodes = [Local(s) for s in shapes]
    for i, t, w in singles:
        nodes[i].require(t, w, Numeral(1))
    for j in reversed(order):
        if parent[j] is None:
            continue
        u, i, t, w = parent[j]
        bound = nodes[j].message(u)
        if bound <= 0:
            return None
        nodes[i].require(t, w, bound)

    radii = [None] * len(nodes)
    for j in order:
        if parent[j] is not None:
            u, i, t, w = parent[j]
            nodes[j].require(u, w, nodes[i].gain(t, radii[i]))
        radii[j] = nodes[j].pick()
        if radii[j] is None:
            if parent[j] is not None:
                raise ArithmeticError("a passed subtree has no lift")
            return None

    cores = [[q.at(r) for q in node.core] for node, r in zip(nodes, radii)]
    probabilities = []
    for w, ends in edges:
        edge = Numeral(str(w))
        for j, u in ends:
            edge /= nodes[j].gain(u, radii[j])
        probabilities.append(edge)
    return radii, cores, probabilities


def report(data):
    result = solve(data)
    if result is None:
        return {"feasible": False}
    radii, cores, probabilities = result
    return {"feasible": True, "radii": list(map(fmt, radii)),
            "cores": [dict(zip(("g", "x", "h1", "h2"), map(fmt, q))) for q in cores],
            "edges": list(map(fmt, probabilities))}


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("usage: python forest.py network.json")
    source = json.loads(Path(sys.argv[1]).read_text(), parse_float=str)
    print(json.dumps(report(source), indent=2))
