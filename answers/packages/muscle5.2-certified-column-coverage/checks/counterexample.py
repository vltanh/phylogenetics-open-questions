#!/usr/bin/env python3
"""Independent literal-position checks for the two-row stopping obstruction.

These finite checks support the source-reviewed general proof; no Lean tool is
called. Column identities are pairs of residue indices, with None for a gap.
"""
from fractions import Fraction
from itertools import combinations, product
import json


def alignment(length, i, j):
    assert 0 <= i < length and 0 <= j < length
    return ([(a, None) for a in range(i)]
            + [(None, b) for b in range(j)]
            + [(i, j)]
            + [(a, None) for a in range(i + 1, length)]
            + [(None, b) for b in range(j + 1, length)])


def check():
    counts = {"literal_alignments": 0, "two_replicate_comparisons": 0,
              "exact_unseen_risk_histories": 0}
    for length in range(1, 13):
        choices = list(product(range(length), repeat=2))
        column_sets = {}
        for i, j in choices:
            cols = alignment(length, i, j)
            assert len(cols) == 2 * length - 1
            assert len(set(cols)) == len(cols)
            assert [a for a, _ in cols if a is not None] == list(range(length))
            assert [b for _, b in cols if b is not None] == list(range(length))
            assert [c for c in cols if None not in c] == [(i, j)]
            for a in range(length):
                expected = a if a < i else j + a
                assert next(c for c, v in enumerate(cols) if v[0] == a) == expected
            for b in range(length):
                expected = i + b if b <= j else length + b - 1
                assert next(c for c, v in enumerate(cols) if v[1] == b) == expected
            column_sets[i, j] = frozenset(cols)
            counts["literal_alignments"] += 1
        assert len(set(column_sets.values())) == length * length
        for p, q in product(choices, repeat=2):
            a, b = column_sets[p], column_sets[q]
            n1, n2 = len(a ^ b), len(a & b)
            assert len(a - b) <= 3 and len(b - a) <= 3
            assert n1 <= 6 and n2 >= max(0, 2 * length - 4)
            if length >= 6:
                assert n2 > n1
            counts["two_replicate_comparisons"] += 1
        if length <= 3:
            for size in range(len(choices) + 1):
                for distinct in combinations(choices, size):
                    seen = frozenset().union(*(column_sets[p] for p in distinct))
                    novel = sum(not cols <= seen for cols in column_sets.values())
                    q = Fraction(novel, length * length)
                    assert q == 1 - Fraction(size, length * length)
                    if size <= 2 * length - 1:
                        assert q >= Fraction((length - 1) ** 2, length * length)
                    counts["exact_unseen_risk_histories"] += 1
    counts["example_L100"] = {
        "columns_per_replicate": 199,
        "risk_after_two_lower": str(1 - Fraction(2, 10000)),
        "risk_at_median_cap_lower": str(Fraction(99 ** 2, 10000)),
    }
    counts["lean_compiled"] = False
    return counts


if __name__ == "__main__":
    print(json.dumps(check(), indent=2, sort_keys=True))
