"""Exact decision proofs, finite power inequalities and multiplicity adjustments."""

from dataclasses import replace
from fractions import Fraction as F
from itertools import product
from math import comb, exp
from pathlib import Path
import random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from certificate import exact_sign, multiply, polynomial, restriction, square_part, trim
from cycle_test import FixedSize, evaluate, simplex_distance, supremum
from nanuq32 import screen
from verify import count_mass, count_triples, direct_ratio


def invalid(check):
    try:
        check()
    except ValueError:
        return
    raise AssertionError("Invalid data or certificate accepted")


def sign_cases():
    floor, alpha = F(1, 6), F(1, 2)
    rng = random.Random(1165)
    for _ in range(50):
        n = rng.randint(1, 10)
        controls = tuple(F(rng.randint(0, 20), 20) for i in range(n))
        scaled = restriction(polynomial(controls), F(0), F(1))
        assert all(evaluate(scaled, F(i, n)) == evaluate(controls, F(i, n)) for i in range(n+1))
        proof = exact_sign(controls, floor, alpha)
        answer = proof.check(controls, floor, alpha)
        if answer == "reject":
            assert all(evaluate(controls, floor + (1-floor)*i/30) <= alpha for i in range(31))
        else:
            assert evaluate(controls, proof.witness) > alpha
            invalid(lambda: replace(proof, witness=F(2)).check(controls, floor, alpha))
    for a, b in product(range(5), repeat=2):
        f = (F(3),)
        for _ in range(a):
            f = multiply(f, (F(-2), F(0), F(1)))
        for _ in range(b):
            f = multiply(f, (F(-1), F(1)))
        g, h = square_part(f)
        assert multiply(multiply(g, g), h) == f
        assert len(g)-1 == 2*(a//2) + b//2
    # alpha - (x^2 - 1/2)^2 / 8 has a rational maximum at an irrational argument.
    controls = restriction(trim((F(15, 32), 0, F(1, 8), 0, F(-1, 8))), F(0), F(1))
    assert min(controls) > 0 and max(controls) < 1
    finite = supremum(controls, floor, F(1, 10**40), 12, alpha)
    assert finite.decision(alpha) == "undecided"
    cert = exact_sign(controls, floor, alpha)
    assert cert.check(controls, floor, alpha) == "reject"
    invalid(lambda: replace(cert, squared=(1,)).check(controls, floor, alpha))
    invalid(lambda: replace(cert, cover=()).check(controls, floor, alpha))
    lower = alpha - F(1, 10**8)
    assert exact_sign(controls, floor, lower).check(controls, floor, lower) == "retain"
    for f in ((), (F(-1, 6), F(7, 6), F(-1)), (F(0), F(1)), (F(1), F(-1))):
        h = restriction(f, F(0), F(1))
        b = tuple(alpha-v for v in h)
        assert exact_sign(b, floor, alpha).check(b, floor, alpha) == "reject"


def decisions():
    y = (10, 9, 1)
    fit = FixedSize(sum(y))
    for alpha, status in ((F(11, 50), "reject"), (F(21, 100), "retain")):
        res = fit.calibrate(y, alpha=alpha, exact=True, budget=0)
        assert res.decision(alpha) == status
        assert res.proof.check(fit.coefficients(y), fit.floor, alpha) == status
    rows = [(60, 60, 30), (40, 40, 0), y, y[::-1]]
    chosen = list(screen(rows))
    assert all(x[0] == F(1, 80) for x in chosen)
    assert chosen[0][1] == "retain" and chosen[1][1] == "reject"
    assert chosen[2] == chosen[3]
    assert all(x[0] == F(1, 20) for x in screen(rows, family=False))
    for data in ([], [(0, 0, 0)], [(1, 2, -1)], [(1.5, 0.5, 2)], [(3, 4)]):
        invalid(lambda: list(screen(data)))


def power():
    for n in (3, 7, 12):
        cells = count_triples(n)
        for y in cells:
            empirical = tuple(F(v, n) for v in y)
            d = simplex_distance(empirical)
            ratio = direct_ratio(y, F(1, 6))
            assert float(ratio) <= exp(-n * float(d)**2 / 2) + 1e-15
            lower = FixedSize(n).calibrate(y).lower
            assert lower <= comb(n+2, 2)*ratio
        for p in ((F(1), F(0), F(0)), (F(1, 2), F(1, 2), F(0)),
                  (F(1, 3),)*3, (F(1, 6), F(1, 4), F(7, 12))):
            for d in (F(1, 3), F(2, 3), F(1), F(3, 2)):
                bad = sum(count_mass(y, p) for y in cells
                          if sum(abs(F(k, n) - x) for k, x in zip(y, p, strict=True)) >= d)
                assert float(bad) <= 6 * exp(-n * float(d)**2 / 2) + 1e-15


if __name__ == "__main__":
    sign_cases()
    decisions()
    power()
    print("Sign proofs, family adjustment and finite tail inequalities passed.")
