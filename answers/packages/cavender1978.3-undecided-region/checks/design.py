#!/usr/bin/env python3
"""Exact finite-grid quartet design and rational primal/dual certificates.

The simplex implementation uses Bland's rule. It is a reference solver, not a
polynomial-time LP implementation. All arithmetic and the certificate audit use
fractions; no floating-point solver or optimizer is trusted.
"""
from __future__ import annotations
import argparse
from fractions import Fraction as F
from itertools import product
import json
from math import factorial
from pathlib import Path


def prod(xs):
    out = F(1)
    for x in xs:
        out *= x
    return out


def observe(bits):
    a, b, c, d, e = bits
    c, d = c ^ e, d ^ e
    if a == b and c == d and a != c:
        return 1
    if a == c and b == d and a != b:
        return 2
    if a == d and b == c and a != b:
        return 3
    return 0


def raw_law(p):
    out = [F(0)] * 4
    for bits in product((0, 1), repeat=5):
        out[observe(bits)] += prod(t if b else 1-t for b, t in zip(bits, p))
    return tuple(out)


def law(p):
    a, b, c, d, e = (1-2*t for t in p)
    x = (1+a*b+c*d-e*(a*c+a*d+b*c+b*d)+a*b*c*d)/8
    y = (1-a*b-c*d+e*(a*c-a*d-b*c+b*d)+a*b*c*d)/8
    z = (1-a*b-c*d+e*(-a*c+a*d+b*c-b*d)+a*b*c*d)/8
    return 1-x-y-z, x, y, z


def counts(n):
    return [(a, b, c, n-a-b-c)
            for a in range(n+1) for b in range(n-a+1) for c in range(n-a-b+1)]


def count_law(n, ps, cs):
    return tuple(F(factorial(n), prod(factorial(x) for x in c))
                 * prod(p**k for p, k in zip(ps, c)) for c in cs)


def relabel_law(ps, true):
    out = list(ps)
    out[1], out[true+1] = out[true+1], out[1]
    return tuple(out)


def build_lp(n, m, alpha, weights=None, *, squared=False):
    assert n >= 0 and m > 0 and 0 < alpha
    cs = counts(n)
    weights = weights or [F(1, len(cs))] * len(cs)
    assert len(weights) == len(cs) and all(w >= 0 for w in weights) and sum(weights) == 1
    nv = 3*len(cs)
    rows = {}
    for s in range(len(cs)):
        a = [F(0)]*nv
        a[3*s:3*s+3] = [F(1)]*3
        rows[tuple(a)] = F(1)
    grid = tuple(F(k*k, 2*m*m) if squared else F(k, 2*m) for k in range(m+1))
    laws = sorted(set(law(p) for p in product(grid, repeat=5)))
    for true in range(3):
        for ps in laws:
            pmf = count_law(n, relabel_law(ps, true), cs)
            a = tuple(pmf[s] if j != true else F(0)
                      for s in range(len(cs)) for j in range(3))
            rows[a] = min(rows.get(a, alpha), alpha)
    A, b = list(rows), list(rows.values())
    c = [weights[s] for s in range(len(cs)) for _ in range(3)]
    return cs, weights, A, b, c


def simplex(A, b, c):
    """Max c*x, A*x<=b, x>=0, from the feasible slack basis."""
    nr, nc = len(A), len(c)
    assert all(v >= 0 for v in b)
    tab = [list(a)+[F(int(i == j)) for j in range(nr)]+[b[i]]
           for i, a in enumerate(A)]
    obj = [-v for v in c]+[F(0)]*(nr+1)
    basis = list(range(nc, nc+nr))
    pivots = 0
    while True:
        entering = next((j for j, x in enumerate(obj[:-1]) if x < 0), None)
        if entering is None:
            break
        eligible = [i for i, row in enumerate(tab) if row[entering] > 0]
        if not eligible:
            raise RuntimeError("LP is unbounded")
        leave = min(eligible, key=lambda i: (tab[i][-1]/tab[i][entering], basis[i]))
        pivot = tab[leave][entering]
        tab[leave] = [x/pivot for x in tab[leave]]
        row = tab[leave]
        for i in range(nr):
            if i == leave:
                continue
            mult = tab[i][entering]
            if mult:
                tab[i] = [x-mult*y for x, y in zip(tab[i], row)]
        mult = obj[entering]
        obj = [x-mult*y for x, y in zip(obj, row)]
        basis[leave] = entering
        pivots += 1
    x = [F(0)]*nc
    for i, j in enumerate(basis):
        if j < nc:
            x[j] = tab[i][-1]
    y = obj[nc:nc+nr]
    certify(A, b, c, x, y)
    return x, y, pivots


def certify(A, b, c, x, y):
    assert all(v >= 0 for v in x)
    assert all(v >= 0 for v in y)
    assert all(sum(a*z for a, z in zip(row, x)) <= rhs for row, rhs in zip(A, b))
    assert all(sum(y[i]*A[i][j] for i in range(len(A))) >= c[j] for j in range(len(c)))
    primal = sum(a*z for a, z in zip(c, x))
    dual = sum(a*z for a, z in zip(b, y))
    assert primal == dual
    return primal


def solve(n, m, alpha, weights=None, *, squared=False):
    cs, ws, A, b, c = build_lp(n, m, alpha, weights, squared=squared)
    x, y, pivots = simplex(A, b, c)
    accepted = certify(A, b, c, x, y)
    gap = F(3*n, 4*m)
    scale = F(m*m, 1+m*m)**(5*n) if squared else alpha/(alpha+gap)
    obj = 1-accepted
    repaired = 1-scale*accepted
    return {
        "n": n, "m": m, "alpha": str(alpha), "variables": len(c), "constraints": len(A),
        "pivots": pivots, "grid_abstention": str(obj), "grid": "squared" if squared else "uniform",
        **({} if squared else {"delta": str(gap)}),
        "scale": str(scale), "repaired_abstention": str(repaired),
        "proved_gap_bound": str(1-scale),
        "counts": cs, "weights": list(map(str, ws)), "primal": list(map(str, x)),
        "dual": list(map(str, y)), "certificate": "exact primal/dual equality"
    }



def regret(n, m, alpha):
    """Minimize excess abstention relative to every feasible competitor."""
    cs, _, A, b, _ = build_lp(n, m, alpha, squared=True)
    grid = tuple(F(k*k, 2*m*m) for k in range(m+1))
    laws = sorted(set(relabel_law(law(p), i)
                      for p in product(grid, repeat=5) for i in range(3)))
    rows = [list(row)+[F(0)] for row in A]
    rhs = list(b)
    oracles = []
    for ps in laws:
        c = [mass for mass in count_law(n, ps, cs) for _ in range(3)]
        x, y, _ = simplex(A, b, c)
        value = certify(A, b, c, x, y)
        rows.append([-v for v in c]+[F(1)])
        rhs.append(1-value)
        oracles.append({'law': list(map(str, ps)), 'commitment': str(value),
                        'primal': list(map(str, x)), 'dual': list(map(str, y))})
    c = [F(0)]*(3*len(cs))+[F(1)]
    x, y, _ = simplex(rows, rhs, c)
    optimum = 1-certify(rows, rhs, c, x, y)
    # At one site, both error and pairwise regret interpolate from the corners.
    scale = F(1) if n <= 1 else F(m*m, 1+m*m)**(5*n)
    gap = 1-scale
    return {'n': n, 'm': m, 'alpha': str(alpha), 'grid': 'squared',
            'grid_regret': str(optimum), 'scale': str(scale),
            'lower': str(max(F(0), optimum-gap)),
            'upper': str(min(F(1), optimum+2*gap)), 'counts': cs,
            'rule': [str(scale*v) for v in x[:-1]],
            'primal': list(map(str, x)), 'dual': list(map(str, y)),
            'oracles': oracles, 'certificate': 'exact primal/dual equality'}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--n', type=int, default=2)
    parser.add_argument('--m', type=int, default=1)
    parser.add_argument('--alpha', default='1/20')
    parser.add_argument('--squared', action='store_true',
                        help='Use j²/(2m²) and a multiplicative risk bound.')
    parser.add_argument('--regret', action='store_true',
                        help='Minimize worst excess abstention using the squared grid.')
    parser.add_argument('--out', type=Path)
    args = parser.parse_args()
    if args.regret:
        result = regret(args.n, args.m, F(args.alpha))
    else:
        result = solve(args.n, args.m, F(args.alpha), squared=args.squared)
    if args.out:
        args.out.write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps({k: v for k, v in result.items()
                      if k not in ('counts', 'weights', 'primal', 'dual', 'rule', 'oracles')}, indent=2))


if __name__ == '__main__':
    main()
