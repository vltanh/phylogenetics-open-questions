#!/usr/bin/env python3
"""Exact finite checks for the valid-column tail and moment identities.

The distribution is built directly by enumerating nonempty column masks and
convolving intersections, rather than from the closed-form joint-tail formula.
This checks finite examples; the all-size argument is the manuscript/Lean draft.
"""

from fractions import Fraction as F
from itertools import product
from math import comb


def columns(k, q):
    all_gaps = (1 << k) - 1
    z = 1 - q**k
    return {
        gaps: q ** gaps.bit_count() * (1 - q) ** (k - gaps.bit_count()) / z
        for gaps in range(all_gaps)
    }


def append_column(dist, col):
    out = {}
    for missing, p in dist.items():
        for gaps, w in col.items():
            result = missing & gaps
            out[result] = out.get(result, F(0)) + p * w
    return out


def main():
    n_joint = n_moments = n_expansions = n_laws = 0
    for k in range(1, 7):
        for q in (F(0), F(1, 5), F(1, 2), F(4, 5)):
            col = columns(k, q)
            assert sum(col.values()) == 1
            assert min(col.values()) >= 0
            all_gaps = (1 << k) - 1
            dist = {all_gaps: F(1)}
            for length in range(6):
                assert sum(dist.values()) == 1
                n_laws += 1
                joint = {}
                for subset in range(1 << k):
                    j = subset.bit_count()
                    p = sum(
                        w for missing, w in dist.items() if missing & subset == subset
                    )
                    expected = ((q**j - q**k) / (1 - q**k)) ** length
                    assert p == expected, (k, q, length, subset, p, expected)
                    assert p <= q ** (length * j)
                    joint[subset] = p
                    n_joint += 1
                for t in (F(1), F(3, 2), F(5, 2), F(4)):
                    moment = sum(w * t ** missing.bit_count() for missing, w in dist.items())
                    expansion = sum((t - 1) ** s.bit_count() * p for s, p in joint.items())
                    bound = (1 + (t - 1) * q**length) ** k
                    assert moment == expansion
                    assert moment <= bound, (k, q, length, t, moment, bound)
                    n_expansions += 1
                    n_moments += 1
                for j in range(k + 1):
                    falling_moment = sum(w * comb(missing.bit_count(), j)
                                         for missing, w in dist.items())
                    assert falling_moment <= comb(k, j) * q ** (length * j)
                if length < 5:
                    dist = append_column(dist, col)
    n_last = 0
    for k in range(1, 4):
        all_gaps = (1 << k) - 1
        for n in range(5):
            for prefix in product(range(all_gaps), repeat=n):
                last = [max((j + 1 for j, gaps in enumerate(prefix)
                             if not gaps & (1 << row)), default=0)
                        for row in range(k)]
                assert all(0 <= j <= n for j in last)
                assert len(set(last) - {0}) <= n
                for length in range(n + 2):
                    cutoff = max(n - length, 0)
                    suffix = prefix[cutoff:]
                    missing = [all(gaps & (1 << row) for gaps in suffix)
                               for row in range(k)]
                    assert [j <= cutoff for j in last] == missing
                    if length <= n:
                        assert len(set(last) - {0}) <= length + sum(missing)
                    n_last += 1
    n_dyadic = 0
    for k in range(1, 33):
        t = (k - 1).bit_length()
        assert k <= 2**t <= 2*k
        for q in (F(0), F(1, 5), F(1, 2), F(4, 5)):
            h = 1
            while q**h > F(1, 2):
                h += 1
            assert k * q ** (h*t) <= 1
            for p in range(5):
                assert (3**p) ** (h*t) <= (2*k) ** (2*h*p)
                n_dyadic += 1
    print(f"PASS: {n_laws} normalized finite-window laws; {n_joint} exact joint tails; "
          f"{n_expansions} subset expansions; {n_moments} moment inequalities; "
          f"{n_last} last-column/window bridges; {n_dyadic} dyadic certificates.")


if __name__ == "__main__":
    main()
