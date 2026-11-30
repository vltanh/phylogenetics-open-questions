#!/usr/bin/env python3
"""Targeted exact checks for the full-split certificate and reconstruction.

The oracle evaluates the source's eight 4|4 differences directly; it does
not call the reconstruction implementation's H, 4|4, or full-weight helpers.
This is executable regression evidence, not a replacement for the theorem.
"""
from fractions import Fraction
from itertools import combinations
from math import comb
from pathlib import Path
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "code"))
from reconstruct_full import decode_side, positive_full_splits


def lookup(table, a, b):
    return table.get((tuple(sorted(a)), tuple(sorted(b))), 0)


def oracle(table, a, b):
    if len(a) == 3:
        return min(lookup(table, a, d) for d in combinations(b, 4))
    if len(b) == 3:
        return oracle(table, b, a)
    all_gaps = []
    for c in combinations(a, 4):
        for d in combinations(b, 4):
            for xside, other in ((c, d), (d, c)):
                for x in xside:
                    t = tuple(y for y in xside if y != x)
                    v = lookup(table, t, other)
                    v -= min(lookup(table, t, e)
                             for e in combinations(other + (x,), 4))
                    all_gaps.append(v)
    return min(all_gaps)


def normalized(a, b):
    return tuple(sorted((tuple(sorted(a)), tuple(sorted(b)))))


def every_full_split(taxa):
    universe = set(taxa)
    for size in range(3, len(taxa) - 2):
        for a in combinations(taxa, size):
            if taxa[0] not in a:
                continue
            yield a, tuple(sorted(universe - set(a)))


def all_septets(taxa):
    for seven in combinations(taxa, 7):
        for t in combinations(seven, 3):
            yield t, tuple(x for x in seven if x not in t)


def check_fixture(name, taxa, table):
    expected = {}
    certificate_checks = 0
    balanced = 0
    for a, b in every_full_split(taxa):
        weight = oracle(table, a, b)
        if weight <= 0:
            continue
        expected[normalized(a, b)] = weight
        if min(len(a), len(b)) < 4:
            continue
        balanced += 1
        for t in combinations(a, 3):
            if taxa[0] not in t:
                continue
            d = min(combinations(b, 4), key=lambda q: lookup(table, t, q))
            assert lookup(table, t, d) > 0
            assert decode_side(taxa, t, d, table) == tuple(a)
            certificate_checks += 1
    output = list(positive_full_splits(taxa, table))
    actual = {normalized(a, b): w for (a, b), w in output}
    assert len(actual) == len(output), "duplicate output"
    assert actual == expected, (name, actual, expected)
    assert balanced <= comb(len(taxa) - 1, 2) * comb(len(taxa) - 3, 4)
    reverse = {normalized(a, b): w for (a, b), w
               in positive_full_splits(tuple(reversed(taxa)), table)}
    assert reverse == expected, "anchor/input order changed full output"
    return {"fixture": name, "taxa": len(taxa), "septet_records": len(table),
            "positive_full_splits": len(actual), "positive_balanced_splits": balanced,
            "minimizing_certificate_checks": certificate_checks}


def main():
    taxa = tuple(range(9))
    target = set(range(4))
    planted = {}
    for i, (t, d) in enumerate(all_septets(taxa)):
        displays = ((set(t) <= target and not set(d) & target)
                    or (set(d) <= target and not set(t) & target))
        # A positive planted full split, with genuinely arbitrary rational
        # perturbations in the complete septet table.
        planted[t, d] = Fraction(30 * displays) + Fraction((17 * i + 11) % 7, 7)
    reports = [check_fixture("planted_with_rational_perturbations", taxa, planted)]
    constant = {k: Fraction(3, 2) for k in all_septets(taxa)}
    reports.append(check_fixture("constant_table_balanced_cancellation", taxa, constant))
    reports.append(check_fixture("zero_table", taxa, {}))
    result = {"status": "passed", "arithmetic": "exact rational", "fixtures": reports}
    text = json.dumps(result, indent=2) + "\n"
    (ROOT / "checks" / "full_results.json").write_text(text)
    print(text, end="")


if __name__ == "__main__":
    main()
