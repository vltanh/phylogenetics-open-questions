"""Small exact examples and independent checks of fitted witnesses."""
from fractions import Fraction as F
from itertools import permutations
from math import prod
import z3
import sympy as sp

from fit import CLOCK, REML, FREE, exact, data_matrix, gram, model, faces


def rat(x):
    return F(x.numerator_as_long(), x.denominator_as_long())


def close_algebraic(x, lo, hi):
    assert z3.is_true(z3.simplify(z3.RealVal(str(lo)) < x))
    assert z3.is_true(z3.simplify(x < z3.RealVal(str(hi))))


def combine(a, b):
    x, l = a
    y, r = b
    w = l+r
    q = sum((u-v)**2 for u,v in zip(x, y))/w
    center = [(r*u+l*v)/w for u,v in zip(x,y)]
    return (center, l*r/w), w, q


def test_rectangle():
    data = [[0,0],[1,0],[0,2],[1,2]]
    for mode, times, target in [(CLOCK, [F(5,8),F(1,4),F(1,4)], F(1,16)),
                                (REML, [F(9,8),F(1,4),F(1,4)], F(1,2))]:
        det, winners = exact(data, mode)
        assert rat(det) == target and list(winners) == [((0,1,2,3),(0,1),(2,3))]
        assert list(map(rat, next(iter(winners.values())))) == times
        records, pivots, energy = [], [], F(0)
        for k in (0,2):
            (u,v), w, q = combine((data[k],times[1]), (data[k+1],times[1]))
            records.append((u, times[0]-times[1]+v))
            pivots.append(w)
            energy += q
        (_, v), w, q = combine(*records)
        assert energy+q == (8 if mode == CLOCK else 6)
        assert prod(pivots)*w*(v if mode == CLOCK else 1) == target
    det, winners = exact(data, FREE)
    assert rat(det) == F(1,2)
    face = ((1,), (1,2,3), (2,), (2,3), (3,))
    assert set(winners) == {face, ((1,),(2,3),(3,)), ((1,2,3),(2,),(2,3))}
    u = sp.Symbol("u")
    t, _, m, num, _ = model(4, gram(data_matrix(data)), FREE, face)
    vals = [u/2,(1-u)/2,(1-u)/2,2-u*(1-u),u/2]
    assert sp.expand(m.subs(dict(zip(t,vals)))) == sp.Rational(1,2)
    assert sp.expand(num.subs(dict(zip(t,vals)))) == 3


def test_line():
    for mode, val in [(CLOCK, F(81,16)),(REML, F(9)),(FREE,F(9))]:
        assert rat(exact([[0],[3]], mode)[0]) == val
        assert exact([[1],[2],[1]], mode) is None
    for order in permutations([0,1,5]):
        x = [[i] for i in order]
        det, winners = exact(x, CLOCK)
        close_algebraic(det, "25.61325", "25.61326")
        expected = tuple(i for i,v in enumerate(order) if v < 5)
        assert list(winners) == [((0,1,2),expected)]
        assert rat(exact(x, FREE)[0]) == 16
    for v in (2, "3/2"):
        _, winners = exact([[0],[1],[v]], CLOCK)
        if v == 2:
            assert list(winners) == [((0,1,2),)]
        else:
            assert list(winners) == [((0,1,2),(1,2))]
    data = [[0],[1],[3],[5]]
    face = ((0,1,2,3),(0,1),(2,3))
    det, fits = exact(data, CLOCK)
    assert list(fits) == [face]
    close_algebraic(det, "36.90506", "36.90507")
    x = sp.Symbol("x")
    poly = sp.Poly(sum(int(str(c))*x**i for i,c in enumerate(det.poly())), x)
    assert poly.degree() == 7 and poly.is_irreducible
    det, fits = exact(data, REML)
    assert rat(det) == 49 and list(fits) == [face]
    assert list(map(rat,fits[face])) == [F(27,4),F(1,2),F(2)]
    assert rat(exact(data, FREE)[0]) == 16


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    assert len(list(faces(4,CLOCK))) == 26
    test_rectangle()
    test_line()
    print("Verified pruning, stationary values, ties and degenerate cases")
