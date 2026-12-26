"""Independent checks of finite fitting and branch subdivision laws."""
from decimal import Decimal, localcontext
from fractions import Fraction as F
from itertools import product
from math import inf

from solver import (Trials, Widget, annotated_trials, exp_bounds, fit, monotone_step,
                    pure_delete_kernel, pure_insert_kernel, score_bounds)


def dec(x):
    return Decimal(x.numerator) / Decimal(x.denominator)


def literal_score(rows, rate):
    return sum(dec(row.time) * (Decimal(row.successes) /
                                ((dec(rate) * dec(row.time)).exp() - 1) - row.failures)
               for row in rows if row.time > 0)


def literal_loglik(rows, rate):
    return sum(row.successes * (1 - (-dec(rate) * dec(row.time)).exp()).ln()
               - row.failures * dec(rate) * dec(row.time)
               for row in rows if row.time > 0)


def check_widgets():
    trace = (Widget(2, "delete", 5), Widget(0, "match", 1),
             Widget(1, "delete", 2), Widget(1, "end", 0))
    t = F(4, 7)
    a, d = annotated_trials(t, 8, trace)
    assert a == Trials(t, 3, 1)
    assert d == Trials(t, 2, 1)
    assert annotated_trials(F(0), 0, (Widget(0, "end", 0),)) == (
        Trials(F(0), 0, 1), Trials(F(0), 0, 0))
    print("Visited branch widget and terminal counts checked, including skipped deletion positions")


def check_fit():
    cases, brackets, monotone = 0, 0, 0
    time_bundles = ((F(1), F(1)), (F(1, 100), F(50)), (F(2, 3), F(5, 7)),
                    (F(1, 13), F(18, 19)), (F(1, 100000), F(100)))
    count_bundles = ((1, 1, 1, 1), (4, 2, 3, 1), (11, 7, 0, 2), (0, 12, 2, 1),
                     (4, 0, 1, 6), (0, 1, 6, 0), (9, 3, 9, 1))
    tolerance = F(1, 10**9)
    with localcontext() as ctx:
        ctx.prec = 100
        for times, (s, f, a, b) in product(time_bundles, count_bundles):
            rows = (Trials(times[0], s, f), Trials(times[1], a, b), Trials(F(0), 0, 8))
            fitted = fit(rows, tolerance)
            assert fitted.kind == "interior" and fitted.high - fitted.low <= tolerance
            assert literal_score(rows, fitted.low) > 0 > literal_score(rows, fitted.high)
            for c in {fitted.low / 2, fitted.high * 2, F(1, 3), F(37, 29)}:
                lo, hi = score_bounds(rows, c, 16)
                value = literal_score(rows, c)
                padding = Decimal(10) ** -85 * max(1, abs(value))
                assert dec(lo) - padding <= value <= dec(hi) + padding
                new = monotone_step(rows, c, tolerance)
                assert literal_loglik(rows, c) <= literal_loglik(rows, new)
                brackets += 1
                monotone += int(new != c)
            if times[0] == times[1]:
                expected = (1 + Decimal(s + a) / (f + b)).ln() / dec(times[0])
                assert dec(fitted.low) < expected < dec(fitted.high)
            cases += 1
        for x in (F(0), F(1, 13), F(5, 4), F(222, 17), F(57)):
            for terms in (3, 9, 16):
                lo, hi = exp_bounds(x, terms)
                assert dec(lo) <= dec(x).exp() <= dec(hi)
    assert fit((Trials(F(0), 1, 2),)).kind == "impossible"
    assert fit((Trials(F(0), 0, 2),)).kind == "flat"
    assert fit((Trials(F(2), 0, 4),)).kind == "zero"
    assert fit((Trials(F(7), 2, 0),)).kind == "infinity"
    assert monotone_step((Trials(F(7), 2, 0),), F(5)) == inf
    assert monotone_step((Trials(F(2), 0, 4),), inf) == 0
    print(f"{cases} certified fits, {brackets} derivative brackets and "
          f"{monotone} strict monotone updates verified")


def literal_gap_mass(before, after, z):
    """Sum independent geometric additions by a direct finite convolution."""
    cap = after - before
    row = [F(0) for _ in range(cap + 1)]
    row[0] = F(1)
    distribution = [z * (1 - z) ** q for q in range(cap + 1)]
    for _ in range(before + 1):
        row = [sum(row[k] * distribution[n - k] for k in range(n + 1))
               for n in range(cap + 1)]
    return row[cap]


def check_subdivision():
    times = (F(1, 10), F(1, 3), F(2, 3), F(7, 8), F(1))
    births = deaths = 0
    for a, b, n, m in product(times, times, range(6), range(11)):
        if m >= n:
            assert pure_insert_kernel(n, m, a) == literal_gap_mass(n, m, a)
            subdivision = sum(pure_insert_kernel(n, k, a) * pure_insert_kernel(k, m, b)
                              for k in range(n, m + 1))
            assert subdivision == pure_insert_kernel(n, m, a * b)
            births += 1
        if m <= n:
            subdivision = sum(pure_delete_kernel(n, k, a) * pure_delete_kernel(k, m, b)
                              for k in range(m, n + 1))
            assert subdivision == pure_delete_kernel(n, m, a * b)
            deaths += 1
    print(f"{births} insertion and {deaths} deletion subdivision laws checked exactly")


def finite_insert_counterexample():
    # Two native single-residue insertion widgets from one residue, and one from empty.
    t, s = F(1, 3), F(1, 4)
    from_empty = {0: 1 - t, 1: t}
    from_one = {}
    for placements in product((False, True), repeat=2):
        count = sum(placements)
        from_one[1 + count] = from_one.get(1 + count, F(0)) + s ** count * (1 - s) ** (2 - count)
    assert from_empty[1] * from_one[2] == F(1, 8)
    assert from_empty[1] * from_one[3] == F(1, 48)
    print("Composing fixed unit insertions yields length two with mass 1/8, absent in a direct widget")


if __name__ == "__main__":
    check_widgets()
    check_fit()
    check_subdivision()
    finite_insert_counterexample()
