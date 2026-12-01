#!/usr/bin/env python3
"""Exact checks of the evaluation algorithm and polynomial proof certificates.

Independent actual-history enumeration is in independent_review.py. Neither
script substitutes for the manuscript proof or for Lean kernel checking.
"""
from __future__ import annotations

import importlib.util
import json
from fractions import Fraction as F
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location("accuracy", ROOT / "src/accuracy.py")
module = importlib.util.module_from_spec(spec)
spec.loader.exec_module(module)


def polynomial_add(a, b):
    c = [F(0)] * max(len(a), len(b))
    for i, value in enumerate(a):
        c[i] += value
    for i, value in enumerate(b):
        c[i] += value
    while len(c) > 1 and c[-1] == 0:
        c.pop()
    return c


def polynomial_scale(a, scale):
    return [scale*x for x in a]


def polynomial_mul(a, b):
    c = [F(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i + j] += x*y
    while len(c) > 1 and c[-1] == 0:
        c.pop()
    return c


def characteristic_at(x):
    # f(x)=x^2-(1-p)^2*x-2*p*(1-p)^3, as exact coefficient lists.
    a = [F(1), F(-2), F(1)]
    b = [F(0), F(2), F(-6), F(6), F(-2)]
    return polynomial_add(polynomial_add(polynomial_mul(x, x),
        polynomial_scale(polynomial_mul(a, x), -1)), polynomial_scale(b, -1))


def run():
    count = 0
    for p in [F(0), F(1, 1000), F(1, 100), F(1, 10), F(1, 5), F(1, 4), F(1, 3), F(1, 2)]:
        q = 1 - p
        a, b = q*q, 2*p*q*q*q
        previous, current = F(1), q
        for n in range(1, 161):
            expected = F(1) if n == 1 else current
            assert module.accuracy_fraction(n, p) == expected, (n, p)
            assert 0 < expected <= 1
            if n >= 2:
                previous, current = current, a*current + b*previous
            count += 1
    # These are polynomial identities, checked by exact coefficient equality.
    assert characteristic_at([F(1)]) == [F(0), F(0), F(5), F(-6), F(2)]
    assert characteristic_at([F(1), F(-1)]) == [F(0), F(-1), F(4), F(-5), F(2)]
    assert characteristic_at([F(1), F(0), F(-5)]) == [F(0), F(0), F(0), F(-16), F(32)]
    assert characteristic_at([F(1), F(0), F(-5), F(16)]) == [F(0), F(0), F(0), F(0), F(64), F(-176), F(256)]
    for n in range(1, 101):
        assert module.accuracy_fraction(n, F(0)) == 1
        assert module.accuracy_fraction(n, F(1, 2)) == F(1, 2**(n-1))
    for n, p in [(0, F(0)), (2, F(-1)), (2, F(3, 4))]:
        try:
            module.accuracy_fraction(n, p)
        except ValueError:
            pass
        else:
            raise AssertionError("invalid parameter accepted")
    return {"exact_matrix_recurrence_comparisons": count,
            "exact_polynomial_certificates": 4,
            "exact_endpoint_checks": 200,
            "invalid_input_checks": 3,
            "lean_compiled": False}


if __name__ == "__main__":
    print(json.dumps(run(), indent=2))
