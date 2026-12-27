"""Exact streaming, acceptance, and finite flow comparison checks."""
from fractions import Fraction as F
from itertools import product
from math import factorial

from decision import HoldingSeries, ExponentialSeries, decide, polynomial_coefficient


def test_series():
    count = 0
    for exits in [(2,), (1, 1), (2, 0), (3, 1, 2, 0), (7, 0, 4, 5)]:
        for horizon in [F(1, 8), F(2, 3), F(1)]:
            series = HoldingSeries(exits, horizon)
            for k in range(13):
                assert series.prefix[-1] == polynomial_coefficient(series.gaps, k)
                assert series.partial == sum(
                    F(factorial(series.n), factorial(series.n+j))
                    * polynomial_coefficient(series.gaps, j) for j in range(k+1)
                )
                bounds = series.enclosure()
                if bounds is not None:
                    lo, hi = bounds
                    assert lo <= hi
                series.advance()
                count += 1
    # For one jump with terminal exit zero, the integral is (1-exp(-rate))/rate.
    for rate in [F(1), F(3), F(7, 2)]:
        series, exp = HoldingSeries([rate, 0], F(1)), ExponentialSeries(-rate)
        for _ in range(30):
            series.advance()
            exp.advance()
        a, b = exp.enclosure()
        lo, hi = series.enclosure()
        assert max(a*lo, (1-b)/rate) <= min(b*hi, (1-a)/rate)
    return count


def test_decisions():
    count = 0
    for p, q, ratio in product((1, 2, 7), (1, 3, 5), (F(1, 2), F(1), F(3, 2))):
        em, en = ExponentialSeries(F(-p)), ExponentialSeries(F(-q))
        for _ in range(28):
            em.advance()
            en.advance()
        am, bm = em.enclosure()
        an, bn = en.enclosure()
        lower = min(1, p * ratio * (1-bn) / (q*(1-am)))
        upper = min(1, p * ratio * (1-an) / (q*(1-bm)))
        for u in (F(1, 10), F(1, 3), F(2, 3), F(9, 10)):
            if not lower <= u <= upper:
                result, degree = decide((p, 0), (q, 0), 1, ratio, u)
                assert result == (u < lower)
                assert degree < 30
                count += 1
    return count


def test_flow():
    count = 0
    uniform = [F(1, 3)] * 3
    rates = [[F(1, 6), F(1, 3), F(1, 2)], [F(2, 5), F(2, 5), F(1, 5)]]
    for A, B in product([F(1, 4), F(1, 3), F(3, 5)], repeat=2):
        rx, ry = rates
        epsilon = min(g/r for law in rates for g, r in zip(uniform, law))
        forward = [A*r*g for r, g in product(rx, uniform)]
        reverse = [B*g*r for g, r in product(uniform, ry)]
        accepted = [min(a, b) for a, b in zip(forward, reverse)]
        collapsed = min(A, B)
        assert sum(accepted) <= collapsed
        assert all(a >= epsilon*collapsed*r*s
                   for a, (r, s) in zip(accepted, product(rx, ry)))
        assert 2 * (collapsed - sum(accepted)) == sum(
            abs(a-b) for a, b in zip(forward, reverse)
        ) - abs(A-B)
        for hx, hy in product(([0, 0, 0], [-2, 1, 3], [2, 2, 2]), repeat=2):
            joint = sum(a*(x-y)**2 for a, (x, y) in zip(accepted, product(hx, hy)))
            mx = sum(r*x for r, x in zip(rx, hx))
            my = sum(r*y for r, y in zip(ry, hy))
            assert joint >= epsilon*collapsed*(mx-my)**2
            count += 1
    return count


if __name__ == "__main__":
    print(f"Verified {test_series()} coefficients, {test_decisions()} certified decisions,"
          f" and {test_flow()} finite flow comparisons.")
