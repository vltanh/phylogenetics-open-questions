#!/usr/bin/env python3
"""Independent exact checks: binomial formula and all small stopping histories."""
import json
from functools import cache
from fractions import Fraction
from math import comb
from pathlib import Path
from evaluate import shifted_row, potential, error_budget, certificate


def closed_form(b, c):
    if c == 0:
        return 18 ** b + 1
    return sum(comb(c + j - 1, j) * 18 ** (b - j)
               for j in range(b + 1)) + comb(b + c, b)


@cache
def attainable_costs(b, c):
    """Every exact terminal/branching policy for the bounded abstract recursion."""
    if b == 0:
        return frozenset({1})
    if c == 0:
        return frozenset({18 ** b})
    vals = {18 ** b}
    vals.update(x + y + 1 for x in attainable_costs(b - 1, c)
                for y in attainable_costs(b, c - 1))
    return frozenset(vals)


def main():
    stats = {"closed_form_cells": 0, "enclosure_cells": 0,
             "diagonal_certificates": 0, "stopping_policy_values": 0,
             "product_potential_cases": 0, "state_guess_cases": 0}
    for c in range(41):
        row = shifted_row(40, c)
        for b, u in enumerate(row):
            assert u == closed_form(b, c), (b, c)
            stats["closed_form_cells"] += 1
            p, e = potential(b, c), error_budget(b, c)
            assert 18 ** b + 1 <= u <= 2 * p
            assert abs(u - p) <= e
            stats["enclosure_cells"] += 1
    for q in range(101):
        cert = certificate(q)
        assert cert["enclosure_pass"] and cert["rate_pass"]
        stats["diagonal_certificates"] += 1
    for b in range(4):
        for c in range(4):
            values = attainable_costs(b, c)
            assert max(values) == shifted_row(b, c)[b] - 1
            stats["stopping_policy_values"] += len(values)
    for g in range(21):
        for b in range(11):
            for c in range(11):
                assert 2 ** g * potential(b, c) <= potential(g + b, c)
                stats["state_guess_cases"] += 1
    for numerator in range(36, 201):
        a = Fraction(numerator, 2)
        critical = a / (a - 1)
        for extra in [Fraction(0), Fraction(1, 100), Fraction(1), Fraction(10)]:
            d = critical + extra
            assert a + d <= a * d
            assert a * d >= Fraction(324, 17)
            stats["product_potential_cases"] += 1
    assert Fraction(18) * Fraction(18, 17) == Fraction(324, 17)
    report = {"status": "pass", "arithmetic": "exact integers and fractions",
              "checks": stats,
              "scope": "finite independent checks; no Lean compilation or BNPP solver validation"}
    Path(__file__).with_name("verification-results.json").write_text(
        json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
