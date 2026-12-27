"""Replay exact source, factorization and step checks, then chart tests."""

from fractions import Fraction as F
from itertools import product
from math import isclose, prod

from attraction import CHOR_B, chart_update, check_regime, folded, likelihood, moments, optima, projected_step, recover


def direct(v):
    found = {}
    for marks in product((0, 1), repeat=5):
        probability = prod((1 - x if k else 1 + x) / 2 for x, k in zip(v, marks, strict=True))
        a, b, c, d, e = marks
        tip = (a, b, c ^ e, d ^ e)
        mask = sum((tip[i] ^ tip[3]) << i for i in range(3))
        found[mask] = found.get(mask, 0) + probability
    return tuple(found[i] for i in (0, 3, 5, 6))


def check_folded():
    values = (F(0), F(1, 3), F(2, 3), F(1))
    for v in product(values, repeat=5):
        assert folded(v) == direct(v)


def check_source_and_neighborhood():
    assert optima(CHOR_B) == (F(7, 10), F(7, 10), F(11, 17), F(1, 3))
    target = (F(476, 800), F(102, 800), F(12, 800), F(6, 800))
    maximum, barrier = check_regime(CHOR_B)
    assert maximum == prod(p**n for p, n in zip(target, CHOR_B, strict=True))
    assert barrier == F(27, 32)
    assert check_regime((1401, 300, 200, 100))[0] > 0
    assert check_regime((1400, 299, 200, 100))[0] > 0
    return maximum, barrier


def check_updates(maximum, barrier):
    state = (F(19, 20), F(14, 19), F(19, 20), F(14, 19), F(13, 20))
    assert likelihood(state) > barrier * maximum
    new = projected_step(state)
    assert likelihood(new) > likelihood(state)
    for i in range(11):
        mid = tuple(a + F(i, 10) * (b - a) for a, b in zip(state, new, strict=True))
        assert likelihood(mid) >= likelihood(state)

    target = tuple(float(x) for x in optima(CHOR_B))
    for lam, sign in product((0, 0.3, 0.5, 0.7, 1), (-1, 1)):
        for j in range(1, 13):
            h = j / 36
            actual = recover((*target[:3], h), lam, sign)
            assert all(isclose(x, y, rel_tol=1e-12) for x, y in zip(
                moments(actual), (*target[:3], h), strict=True))
        start = recover((0.68, 0.72, 0.61, 0.26), lam, sign)
        result = chart_update(start, 1)
        expected = recover(target, lam, sign)
        assert all(isclose(x, y, rel_tol=1e-12) for x, y in zip(result, expected, strict=True))
    for sign in (-1, 1):
        middle = recover((*target[:3], 0.0), 0.5, sign)
        assert isclose(likelihood(middle), float(maximum * barrier), rel_tol=1e-12)


if __name__ == "__main__":
    check_folded()
    check_updates(*check_source_and_neighborhood())
    print("1,024 folded-probability checks, exact barrier and projected step, and inverse chart checks passed.")
