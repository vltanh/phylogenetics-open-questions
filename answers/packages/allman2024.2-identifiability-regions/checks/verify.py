"""Check exact formula conversions and boundary cases, then run the supporting scripts."""

from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path
from random import Random
import json
import subprocess
import sys

import sympy as sp
from single.common import in_imA_poly, in_imS, theta_data_A
import triangle as tr

HERE = Path(__file__).resolve().parent


def change_of_chart():
    a, b, u, r, X, Y, Z = sp.symbols("a b u r X Y Z")
    A = 1 + u*r
    F = 1 + 2*u*r + u*r**2
    D = a*r*A + b*(1+r)
    N1, N2 = F*(u*r-b)-A*D, F*(1-a*r)-(1+r)*D
    E1, E2 = D+b-u*r, D+a*u*r**2-u*r
    J = u*r-X*D
    sub = {tr.al: 1+a, tr.be: 1+b, tr.ta: 1-u, tr.P: r/(1+r), tr.sX_: X}
    for (formula, _), odds in zip(tr.CONSTRAINTS, (D, N1, N2, E1, E2, J), strict=True):
        degree = sp.degree(odds, r)
        assert sp.cancel(formula.subs(sub)*(1+r)**degree - odds) == 0
    assert sp.cancel(tr.PHI.subs(sub)*(1+r)**2 - F) == 0
    assert sp.cancel((tr.P-Y).subs(sub)*(1+r) - (r-Y*(1+r))) == 0
    assert sp.cancel((1-tr.P-Z*(1-tr.ta*tr.P)).subs(sub)*(1+r) - (1-Z*A)) == 0
    assert sp.expand(sp.discriminant(J, r)-((u-X*(a+b))**2-4*X**2*a*u*b)) == 0
    print("PASS bounded chart, odds, endpoint inequalities and fold")


def barriers():
    half = Q(1, 2)
    d = tr.forward((half,)*7)
    for name in "YZ":
        X, Y, Z, *_ = e = tr.relabel(d, name)
        alpha, beta, tau = tr.ratios(e)
        a, b, u = alpha-1, beta-1, 1-tau
        r = sp.Symbol("r")
        D = a*r*(1+u*r)+b*(1+r)
        F = 1+2*u*r+u*r**2
        faces = (F*(u*r-b)-(1+u*r)*D, D+b-u*r,
                 F*(1-a*r)-(1+r)*D, D+a*u*r*r-u*r,
                 u*r-X*D, r-Y*(1+r), 1-Z*(1+u*r))
        for f, g in combinations((sp.Poly(v, r) for v in faces), 2):
            def minor(i, j):
                return f.nth(i)*g.nth(j)-f.nth(j)*g.nth(i)
            size = max(f.degree(), g.degree())
            B = sp.Matrix([[minor(0, 1), minor(0, 2), minor(0, 3)],
                           [minor(0, 2), minor(0, 3)+minor(1, 2), minor(1, 3)],
                           [minor(0, 3), minor(1, 3), minor(2, 3)]])
            assert B[:size, :size].det() != 0 and f.resultant(g) != 0
    print("PASS simultaneous avoidance of the collision equations")


def fibre_tests():
    for args, expected in (("1/2 1/2 1 1 1/2 9/10 9/10", True),
                           ("1/2 1/2 1/2 1/2 1 1/2 1/2", False),
                           ("1/2 1/2 1/2 1/2 1/2 1 1", False)):
        x = tr.forward(tuple(map(Q, args.split())))
        piece = [('point', Q(3, 4), Q(3, 4), Q(3, 4))]
        assert tr.fibre_X(x, 'closed') == piece
        assert tr.fibre_X(x, 'allowed') == (piece if expected else [])
        assert tr.fibre_X(x, 'strict') == []
        assert tr.image_status(x) == dict(attainable=expected, interior=False, closure=True, frontier=True)
    for args in ("1/2 1/2 1 1 1/2 9/10 9/10", "2/5 1/2 1 1 1/2 19/20 19/20"):
        d = tr.forward(tuple(map(Q, args.split())))
        assert tr.image_status(d)['frontier']
        X, Y, Z = d[:3]
        alpha, beta, tau = tr.ratios(d)
        g, x, *_ = map(sp.Rational, args.split())
        p = g+(1-g)*x
        r = p/(1-p)
        w = r/2
        for epsilon in (sp.Rational(1, 100), sp.Rational(1, 10**7)):
            scale = 1-(1+w)*epsilon
            updated = X/scale
            u = 1-tau
            a = (alpha-1)*scale
            b = beta-1+(alpha-1)*epsilon*w*(1+u*w)
            y = (updated, Y, Z, (1+a)*updated*Y, (1+b)*updated*Z, d[5])
            assert not tr.fibre_X(y)
    assert tr.image_status((1,)*6) == dict(attainable=False, interior=False, closure=True, frontier=True)
    assert not tr.image_status((2, 1, 1, 2, 2, 1))["closure"]
    assert tr.image_status(tr.forward((Q(1, 2),)*7))['interior']
    x = tr.forward((Q(1, 2),)*7)
    for kind, lo, hi, point in tr.fibre_X(x, "closed"):
        if kind == "point" and lo != hi:
            assert lo < point < hi
            poly = sp.Poly(sp.minpoly(point, tr.P), tr.P)
            ratios = dict(zip((tr.al, tr.be, tr.ta), tr.ratios(x)))
            assert any(sp.Poly(f.subs(ratios), tr.P).rem(poly).is_zero for f in (tr.N1, tr.N2))
    data = tuple(map(Q, "1/2 1/2 1/2 24/91 12/49 22/91".split()))
    h = tr.compare(data)
    assert h == dict(placements=['X'], limiting=['X', 'Y'], identifiable=True, frontier=True)
    alpha, beta, tau = tr.ratios(data)
    base = tr.chart(sp.Rational(5, 6), tau, alpha, beta, *data[:3])
    assert tr.status(base) == h
    for d in ((3, 1, "1/2"), (1, 3, "1/2"), ("96/91", "88/91", "48/49")):
        assert tr.ratio_status(d)['frontier']
    assert tr.ratio_status(("3/2", 1, "1/2"))['attainable']
    assert not tr.ratio_status(("9/10", "9/10", "4/5"))['limiting']
    assert tr.fibre_X((0,)*6) == []
    assert tr.fibre_X((1,)*6) == []
    try:
        tr.status((0,)*7)
    except ValueError:
        pass
    else:
        raise AssertionError("invalid parameter accepted")
    rng = Random(71)
    for _ in range(48):
        p = tuple(sp.Rational(rng.randrange(1, 20), 20) for _ in range(7))
        x = tr.forward(p)
        a, b, t = tr.ratios(x)
        assert tr.chart(p[0]+(1-p[0])*p[1], t, a, b, *x[:3]) == p
        assert tr.fibre_X(x, "strict")
        assert tr.ratio_status((a, b, t))['attainable']
    print("PASS strict, allowed and closed fibres, isolated cuts, rational inverses and endpoint rays")


def singleton_tests():
    for data, labels, boundary in (
        (("1/20", "5/8", "1/10"), ["S", "B"], []),
        (("1/3", "5/8", "2/3"), ["S"], ["S"]),
        (("5/16", "5/8", "5/8"), ["S"], ["S"]),
        (("4191/6400", "11/10", "127/256"), ["A"], []),
        (("71064/180625", "18/25", "658/1445"), ["A"], ["A"]),
        (("71064/180625", "658/1445", "18/25"), ["B"], ["B"]),
        (("1/4", "1/2", "1/2"), ["A", "B"], []),
    ):
        result = tr.one_singleton(data)
        assert (result["placements"], result["frontier"]) == (labels, boundary)
    assert tr.two_singletons("1") == dict(placements=["B"], identifiable=True, frontier=True)
    assert tr.two_singletons("5/4")["placements"] == []
    assert tr.two_singletons("999/1000")["placements"] == ["S1", "S2", "B"]
    rng = Random(37)
    for _ in range(1200):
        row = tuple(Q(rng.randint(1, 49), 50) for _ in range(6))
        for data in (row[:3], theta_data_A(*row)):
            m, a, b = data
            expected = {"S": in_imS(m, a, b), "A": in_imA_poly(m, a, b),
                        "B": in_imA_poly(m, b, a)}
            result = tr.one_singleton(data)
            assert result["placements"] == [k for k, v in expected.items() if v]
    print("PASS singleton inequalities, mirror arcs, excluded pieces and attainment at one")


def sections():
    g, x = Q(1, 2), Q(3, 5)
    p, q = Q(1, 3), Q(3, 4)
    for h, k in ((1, 1), (Q(3, 10), 1), (1, Q(7, 10)), (Q(3, 10), Q(7, 10))):
        K, P, R, M, _, _ = d = tr.forward((g, x, h, k, 1, 1, 1))
        rho_a, _, rho_s = tr.ratios(d)
        for delta in (-Q(1, 10000), Q(0), Q(1, 10000)):
            t, A, B = rho_s+delta, p*P-delta, q*R+2*delta
            r = (1-P)/(1-t*P)
            theta = ((1-r)/(2-P-r), P+r-1, h, k, 1, A/P, B/r)
            assert all(0 < z < 1 for z in (*theta[:2], *theta[5:]))
            _, a, b, _, _, m = tr.forward(theta)
            assert (m, a, b) == (t*A*B, A, B)
            if delta == 0:
                assert theta == (g, x, h, k, 1, p, q)
            t, A, B = rho_a+delta, p*K+delta, q*P-2*delta
            H = g**2*(1-t*P)
            J = (1-g)*(g*(1-t*P)+(t-1)*P)
            G = M-t*P*K
            h1, k1 = h-max(G, 0)/H, k+min(G, 0)/J
            assert 0 < h1 <= h and 0 < k1 <= k
            gain = tr.forward((g, x, h1, k1, 1, 1, 1))[0]
            theta = (g, x, h1, k1, A/gain, B/P, 1)
            assert all(0 < z < 1 for z in theta[4:6])
            a, b, _, m, _, _ = tr.forward(theta)
            assert (m, a, b) == (t*A*B, A, B)
            if delta == 0:
                assert theta == (g, x, h, k, p, q, 1)
    print("PASS local sections through edge equalities and interior cycles")


def cli_tests():
    for arg, wanted in (
        ("--image 1 1 1 1 1 1", {"attainable": False, "frontier": True, "closure": True}),
        ("--image 1/2 1/2 1/2 24/91 12/49 22/91", {"attainable": True, "interior": True}),
        ("--parameters 1/2 7/10 9/10 1/5 3/5 3/10 3/10", {"placements": ["X"], "frontier": False}),
        ("--data 1/2 1/2 1/2 24/91 12/49 22/91", {"placements": ["X"], "frontier": True}),
        ("--single 1/20 5/8 1/10", {"placements": ["S", "B"], "frontier": []}),
        ("--double 1", {"placements": ["B"], "frontier": True}),
        ("--ratios 1 3 1/2", {"attainable": False, "frontier": True}),
    ):
        output = subprocess.check_output([sys.executable, "-B", str(HERE / "triangle.py"),
                                          *arg.split()], text=True)
        data = json.loads(output)
        assert all(data[k] == v for k, v in wanted.items()), (arg, data)
    print("PASS command line input order and JSON output")


def contractions():
    rng = Random(351)
    for _ in range(64):
        X, Y, Z = (Q(rng.randint(1, 18), 19) for _ in range(3))
        d = (X, Y, Z, X*Y, X*Z, Y*Z)
        assert tr.placements(d, "closed") == []
        assert tr.image_status(d)["frontier"]
        assert tr.one_singleton((X*Y, X, Y))["placements"] == ["A", "B"]
        assert tr.two_singletons(X)["placements"] == ["S1", "S2", "B"]
    print("PASS contracted tree coordinates on fixed local partitions")


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    change_of_chart()
    barriers()
    fibre_tests()
    singleton_tests()
    sections()
    contractions()
    cli_tests()
    for script in ("verify_triangle.py", "pullback_nonzero.py", "witnesses.py", "example4.py",
                   "fast_vs_exact.py", *sorted((HERE / "single").glob("check_*.py"))):
        path = HERE / script
        run = subprocess.run([sys.executable, "-B", str(path)], cwd=path.parent,
                             text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if run.returncode or "FAIL" in run.stdout:
            raise SystemExit(run.stdout)
        print("PASS", path.name)


if __name__ == "__main__":
    main()
