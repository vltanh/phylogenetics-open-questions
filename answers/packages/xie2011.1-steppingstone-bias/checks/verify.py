#!/usr/bin/env python3
"""Independent finite checks, using rational arithmetic and 100-digit logs.

No Lean compiler is invoked.  The symbolic proofs do not depend on these tests.
"""
from decimal import Decimal, localcontext
from fractions import Fraction as F
from itertools import product
from math import comb
import json


def dec(x):
    x = F(x)
    return Decimal(x.numerator) / Decimal(x.denominator)


def root_sum(t, pattern=(1, 0, 0, 0), split=((0, 1), (2, 3))):
    def p(a, b):
        return 1 - t if a == b else t
    ans = F(0)
    for r, s in product(range(2), repeat=2):
        term = F(1, 2) * p(r, s)
        for leaf in split[0]:
            term *= p(r, pattern[leaf])
        for leaf in split[1]:
            term *= p(s, pattern[leaf])
        ans += term
    return ans


def likelihood_polynomial(t):
    return (1 - (1 - 2 * t) ** 4) / 16


def finite_expectation(q, low, count):
    """Independent binomial-count implementation, not the Lean list recursion."""
    total_p = F(0)
    mean = F(0)
    meanlog = Decimal(0)
    for high_count in range(count + 1):
        mass = F(comb(count, high_count)) * q ** high_count * (1 - q) ** (count - high_count)
        weight = (high_count + (count - high_count) * low) / count
        total_p += mass
        mean += mass * weight
        meanlog += dec(mass) * dec(weight).ln()
    assert total_p == 1
    assert mean == (1 - q) * low + q
    return mean, meanlog


def discrete_tail_integral(atoms, masses, count):
    cuts = sorted(set([F(0), *atoms]))
    return sum((b - a) * sum(p for x, p in zip(atoms, masses) if x > a) ** count
               for a, b in zip(cuts, cuts[1:]))


def main():
    counts = {"quartet_root_sums": 0, "tail_identities": 0,
              "sample_log_bounds": 0, "finite_ladders": 0, "inverse_quartets": 0}
    with localcontext() as ctx:
        ctx.prec = 100
        tol = Decimal("1e-80")
        splits = [((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2))]
        for denominator in [8, 12, 20, 32, 64, 128]:
            for numerator in range(1, denominator // 4 + 1):
                t = F(numerator, denominator)
                for split in splits:
                    assert root_sum(t, split=split) == likelihood_polynomial(t)
                    counts["quartet_root_sums"] += 1
        assert root_sum(F(1, 4)) == F(15, 256)

        laws = [([F(0), F(1), F(3)], [F(1, 2), F(1, 3), F(1, 6)]),
                ([F(1, 2), F(2), F(7)], [F(1, 5), F(2, 5), F(2, 5)]),
                ([F(1), F(4)], [F(1, 2), F(1, 2)])]
        for atoms, masses in laws:
            for count in range(1, 6):
                minimum_mean = F(0)
                for ix in product(range(len(atoms)), repeat=count):
                    values = [atoms[i] for i in ix]
                    probability = F(1)
                    for i in ix:
                        probability *= masses[i]
                    minimum_mean += probability * min(values)
                    for delta in [F(1, 7), F(1, 2), F(1)]:
                        sample_mean = sum((-dec(delta * y)).exp() for y in values) / count
                        cost = -sample_mean.ln()
                        low = dec(delta * min(values))
                        high = low + Decimal(count).ln()
                        assert low - tol <= cost <= high + tol
                        counts["sample_log_bounds"] += 1
                assert minimum_mean == discrete_tail_integral(atoms, masses, count)
                counts["tail_identities"] += 1

        # Unequal ladders: cumulative integer temperatures divided by their sum.
        # R = total * scale * log(2), so every weight and state probability is rational.
        patterns = [[1], [1, 1], [1, 3, 2], [2, 1, 4, 3], [1] * 9]
        for increments in patterns:
            total = sum(increments)
            for scale in [1, 3, 7, 19, 47]:
                for base_count in range(1, 6):
                    R = Decimal(total * scale) * Decimal(2).ln()
                    evidence = (1 + F(1, 2 ** (total * scale))) / 2
                    prod_means = F(1)
                    expected_log = Decimal(0)
                    gap_sum = Decimal(0)
                    cumulative = 0
                    for j, step in enumerate(increments):
                        q = 1 / (1 + F(1, 2 ** (cumulative * scale)))
                        low = F(1, 2 ** (step * scale))
                        count = base_count + (j % 3)
                        mean, meanlog = finite_expectation(q, low, count)
                        exact_ratio = (1 + F(1, 2 ** ((cumulative + step) * scale))) / (
                            1 + F(1, 2 ** (cumulative * scale)))
                        assert mean == exact_ratio
                        gap = dec(mean).ln() - meanlog
                        assert gap >= -tol
                        prod_means *= mean
                        expected_log += meanlog
                        gap_sum += gap
                        cumulative += step
                    bias = dec(evidence).ln() - expected_log
                    assert prod_means == evidence
                    assert abs(bias - gap_sum) < tol
                    lower = dec(F(1, 2 ** base_count) * F(increments[0], total)) * R - Decimal(2).ln()
                    assert bias >= lower - tol
                    counts["finite_ladders"] += 1

        # Separate inverse-map check, using two square roots and direct root-state summation.
        for exponent in range(1, 111):
            z = Decimal(2) ** (-exponent)
            t = (1 - (1 - Decimal(15) * z / 16).sqrt().sqrt()) / 2
            assert 0 < t <= Decimal(1) / 4
            direct = Decimal(0)
            for r, s in product(range(2), repeat=2):
                def p(a, b):
                    return 1 - t if a == b else t
                direct += Decimal("0.5") * p(r, 1) * p(r, 0) * p(r, s) * p(s, 0) ** 2
            assert abs(direct - Decimal(15) * z / 256) < tol
            counts["inverse_quartets"] += 1
    print(json.dumps({"status": "passed", "checks": counts,
                      "scope": "independent finite checks; not a Lean compilation"}, indent=2))


if __name__ == "__main__":
    main()
