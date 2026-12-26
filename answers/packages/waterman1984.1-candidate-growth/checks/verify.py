#!/usr/bin/env python3
"""Exact checks against the original block-gap DP, not the theorem's closed form.

This is a finite transcription check, not a proof of any unrestricted theorem.
Uses Python's standard library only.  Run from any directory.
"""
from fractions import Fraction as Q
from itertools import product
import json


def example_gap(k):
    return Q(k) + Q(k, k + 1)


def affine_gap(k):
    return Q(0) if not k else Q(3, 2) + Q(k, 3)


def harmonic_gap(k):
    return sum((Q(1, r) for r in range(1, k + 1)), Q(0))


def linear_gap(k):
    return Q(k)


def original_dp(a, b, w, delta):
    n, m = len(a), len(b)
    d = [[Q(0)] * (m + 1) for _ in range(n + 1)]
    e = [[None] * (m + 1) for _ in range(n + 1)]
    for j in range(1, m + 1):
        e[0][j] = min(d[0][k] + w(j - k) for k in range(j))
        d[0][j] = e[0][j]
    for i in range(1, n + 1):
        d[i][0] = min(d[k][0] + w(i - k) for k in range(i))
        for j in range(1, m + 1):
            e[i][j] = min(d[i][k] + w(j - k) for k in range(j))
            vertical = min(d[k][j] + w(i - k) for k in range(i))
            diagonal = d[i - 1][j - 1] + delta(a[i - 1], b[j - 1])
            d[i][j] = min(e[i][j], vertical, diagonal)
    return d, e


def main():
    counts = {"identical_input_cases": 0, "prefix_distances": 0,
              "horizontal_minima": 0, "candidate_memberships": 0,
              "strict_admission_inequalities": 0,
              "permanent_domination_inequalities": 0,
              "exact_scan_identities": 0, "gap_law_checks": 0}
    gap_functions = [example_gap, affine_gap, harmonic_gap, linear_gap]
    scoring = [lambda x, y: Q(x != y),
               lambda x, y: Q(0) if x == y else Q(1, 5),
               lambda x, y: Q(0) if x == y else Q(1, 3) if x < y else Q(7, 2)]
    for w in gap_functions:
        for a in range(16):
            assert w(a) >= 0
            for b in range(16):
                assert w(a + b) <= w(a) + w(b)
                if a <= b:
                    assert w(a) <= w(b)
                counts["gap_law_checks"] += 1
    for k in range(16):
        w = example_gap
        assert w(k) >= k
        assert w(k + 1) > w(k)
        assert w(k + 2) - w(k + 1) < w(k + 1) - w(k)
        assert ((w(k + 1) - w(k)) - (w(k + 2) - w(k + 1)) ==
                Q(2, (k + 1) * (k + 2) * (k + 3)))
    for n in range(7):
        for word in product(range(2), repeat=n):
            for w in gap_functions:
                strict = w is not linear_gap
                for delta in scoring:
                    d, e = original_dp(word, word, w, delta)
                    counts["identical_input_cases"] += 1
                    historical = []
                    for i in range(n + 1):
                        for j in range(n + 1):
                            assert d[i][j] == w(abs(i - j))
                            counts["prefix_distances"] += 1
                        s = []
                        for j in range(1, n + 1):
                            expected_e = (w(i + 1 - j) + w(1)
                                          if j <= i + 1 else w(j - i))
                            assert e[i][j] == expected_e
                            counts["horizontal_minima"] += 1
                            l = j - 1
                            actual = e[i][j] == d[i][l] + w(1)
                            expected = (l <= i or w(l + 1 - i) == w(l - i) + w(1))
                            assert actual == expected
                            counts["candidate_memberships"] += 1
                            if actual:
                                s.append(l)
                            if l <= i:
                                for k in range(l):
                                    assert d[i][l] + w(1) < d[i][k] + w(l + 1 - k)
                                    counts["strict_admission_inequalities"] += 1
                                    for future in range(l + 1, n + 1):
                                        assert d[i][l] + w(future - l) < d[i][k] + w(future - k)
                                        counts["permanent_domination_inequalities"] += 1
                        if strict:
                            assert s == list(range(min(i + 1, n)))
                        historical.append(s)
                    if strict:
                        scans = sum(sum(k < j for k in historical[i])
                                    for i in range(1, n + 1)
                                    for j in range(1, n + 1))
                        assert 3 * scans + n == n ** 3 + 3 * n ** 2
                        if n:
                            assert n ** 3 <= 3 * scans and scans <= n ** 3
                        counts["exact_scan_identities"] += 1
    counts["distinct_homopolymer_cases"] = 0
    counts["distinct_homopolymer_prefix_values"] = 0
    counts["distinct_homopolymer_minima"] = 0
    counts["distinct_homopolymer_memberships"] = 0
    counts["distinct_homopolymer_strict_comparisons"] = 0
    for r in [Q(0), Q(1, 8), Q(1, 3), Q(1, 2), Q(3, 4), Q(1)]:
        for n in range(11):
            delta = lambda x, y: Q(0) if x == y else 2 * r
            d, e = original_dp([0] * n, [1] * n, example_gap, delta)
            v = lambda k: example_gap(k) - r * k
            counts["distinct_homopolymer_cases"] += 1
            for i in range(n + 1):
                for j in range(n + 1):
                    assert d[i][j] == 2 * r * min(i, j) + example_gap(abs(i - j))
                    counts["distinct_homopolymer_prefix_values"] += 1
                for j in range(1, n + 1):
                    ev = v(i + 1 - j) + v(1) if j <= i + 1 else v(j - i)
                    assert e[i][j] == r * (i + j) + ev
                    counts["distinct_homopolymer_minima"] += 1
                    l = j - 1
                    assert (e[i][j] == d[i][l] + example_gap(1)) == (l <= i)
                    counts["distinct_homopolymer_memberships"] += 1
                    if l <= i:
                        for k in range(l):
                            for future in range(l + 1, n + 1):
                                assert (d[i][l] + example_gap(future - l) <
                                        d[i][k] + example_gap(future - k))
                                counts["distinct_homopolymer_strict_comparisons"] += 1
    print(json.dumps({"result": "passed", "arithmetic": "fractions.Fraction",
                      "scope": "all binary identical words of lengths 0..6, four gap laws, three substitution tables; distinct homopolymers of lengths 0..10 at six mismatch costs in [0,2]",
                      "counts": counts}, indent=2))


if __name__ == "__main__":
    main()
