#!/usr/bin/env python3
"""Independent finite checks of the raw-shape/anchor correspondence.

Profiles are literal columns of bit masks: bit r is one iff row r contains a
letter.  We enumerate actual column merges, calculate every row's last letter
in the resulting merge, and group equal last-letter positions.  This does not
use a compressed-state recurrence to generate the shapes being checked.

The Delannoy oracle uses its binomial closed form, independently of the merge
enumerator.  All checks use exact integers and the Python standard library.
Run directly for a JSON report, or pass --report PATH to also save the report.
These finite checks are not a substitute for the general mathematical proof.
"""

from __future__ import annotations

import argparse
import json
from functools import lru_cache
from itertools import product
from math import comb
from pathlib import Path


# Each step says which of the two original profile columns is consumed.
LEFT = (1, 0)
RIGHT = (0, 1)
TOGETHER = (1, 1)


@lru_cache(maxsize=None)
def column_merges(m: int, n: int) -> tuple[tuple[tuple[int, int], ...], ...]:
    """Every literal order-preserving merge of m and n profile columns."""
    if m == 0 and n == 0:
        return ((),)
    result: list[tuple[tuple[int, int], ...]] = []
    if m:
        result.extend(path + (LEFT,) for path in column_merges(m - 1, n))
    if n:
        result.extend(path + (RIGHT,) for path in column_merges(m, n - 1))
    if m and n:
        result.extend(path + (TOGETHER,) for path in column_merges(m - 1, n - 1))
    return tuple(result)


def delannoy(m: int, n: int) -> int:
    """Closed-form oracle; not the recurrence used by column_merges."""
    return sum(comb(m, j) * comb(n, j) * 2**j for j in range(min(m, n) + 1))


def last_positions(profile: tuple[int, ...], rows: int) -> tuple[int, ...]:
    """Positive original column indices; zero represents an unseen row."""
    return tuple(
        max((j + 1 for j, mask in enumerate(profile) if mask & (1 << row)), default=0)
        for row in range(rows)
    )


def anchor_count(profile: tuple[int, ...], rows: int) -> int:
    return len(set(last_positions(profile, rows)) - {0})


def literal_shape(
    left: tuple[int, ...],
    right: tuple[int, ...],
    path: tuple[tuple[int, int], ...],
    left_rows: int,
    right_rows: int,
) -> tuple[tuple[int, ...], ...]:
    """The actual ordered partition of rows by final letter timestamp.

    The common timestamp zero is fixed before every positive timestamp.  It
    groups *all* rows, from either input, that have not yet contained a letter.
    No empty sentinel block is retained when every row has been seen.
    """
    last = [0] * (left_rows + right_rows)
    i = j = 0
    for timestamp, (take_left, take_right) in enumerate(path, 1):
        if take_left:
            for row in range(left_rows):
                if left[i] & (1 << row):
                    last[row] = timestamp
            i += 1
        if take_right:
            for row in range(right_rows):
                if right[j] & (1 << row):
                    last[left_rows + row] = timestamp
            j += 1
    assert i == len(left) and j == len(right)
    return tuple(
        tuple(row for row, value in enumerate(last) if value == timestamp)
        for timestamp in sorted(set(last))
    )


def raw_shapes(
    left: tuple[int, ...], right: tuple[int, ...], left_rows: int, right_rows: int
) -> set[tuple[tuple[int, ...], ...]]:
    return {
        literal_shape(left, right, path, left_rows, right_rows)
        for path in column_merges(len(left), len(right))
    }


def maximum_gap_run(profile: tuple[int, ...], rows: int) -> int:
    """Includes initial, internal, and terminal gap runs, and all-gap rows."""
    largest = 0
    for row in range(rows):
        current = 0
        for mask in profile:
            current = 0 if mask & (1 << row) else current + 1
            largest = max(largest, current)
    return largest


def verify_exhaustive_identity() -> dict[str, object]:
    pairs = merges = valid_pairs = sentinel_pairs = 0
    sizes = ((1, 1, 3, 3), (2, 2, 3, 3), (3, 2, 2, 3))
    for a, b, m, n in sizes:
        paths = column_merges(m, n)
        assert len(paths) == delannoy(m, n)
        for left in product(range(1 << a), repeat=m):
            for right in product(range(1 << b), repeat=n):
                expected = delannoy(anchor_count(left, a), anchor_count(right, b))
                actual = raw_shapes(left, right, a, b)
                assert len(actual) == expected, (a, b, left, right, len(actual), expected)
                pairs += 1
                merges += len(paths)
                valid_pairs += int(all(left) and all(right))
                sentinel_pairs += int(
                    0 in last_positions(left, a) or 0 in last_positions(right, b)
                )
    assert pairs == 8256 and merges == 364480
    return {
        "profile_sizes_a_b_m_n": sizes,
        "profile_pairs": pairs,
        "literal_column_merges": merges,
        "pairs_with_no_null_columns": valid_pairs,
        "pairs_with_unseen_rows": sentinel_pairs,
        "passed": True,
    }


def verify_sentinels() -> dict[str, object]:
    # The expected ordered partitions below are written independently.
    cases = (
        ((), (), 2, 3, {((0, 1, 2, 3, 4),)}),
        ((0, 0), (), 2, 1, {((0, 1, 2),)}),
        ((), (1, 0), 2, 2, {((0, 1, 3), (2,))}),
        ((1, 0), (0, 0), 2, 2, {((1, 2, 3), (0,))}),
        (
            (1,),
            (1,),
            2,
            2,
            {((1, 3), (0,), (2,)), ((1, 3), (2,), (0,)), ((1, 3), (0, 2))},
        ),
        ((3,), (3,), 2, 2, {((0, 1), (2, 3)), ((2, 3), (0, 1)), ((0, 1, 2, 3),)}),
    )
    for left, right, a, b, expected in cases:
        assert raw_shapes(left, right, a, b) == expected
        assert len(expected) == delannoy(anchor_count(left, a), anchor_count(right, b))
    return {"explicit_boundary_cases": len(cases), "passed": True}


def verify_window_and_gap_bounds() -> dict[str, object]:
    profiles = prefixes = windows = 0
    for rows, columns in ((1, 4), (2, 4), (3, 3)):
        for profile in product(range(1 << rows), repeat=columns):
            gap = maximum_gap_run(profile, rows)
            profiles += 1
            for length in range(columns + 1):
                prefix = profile[:length]
                r = anchor_count(prefix, rows)
                assert r <= gap + 1
                prefixes += 1
                for window in range(length + 1):
                    recent = prefix[length - window :]
                    tail_rows = sum(
                        not any(mask & (1 << row) for mask in recent)
                        for row in range(rows)
                    )
                    assert r <= window + tail_rows
                    windows += 1
    return {
        "literal_profiles": profiles,
        "prefix_gap_caps": prefixes,
        "window_plus_tail_caps": windows,
        "passed": True,
    }


def verify_sharp_gap_caps() -> dict[str, object]:
    # One letter per row, in a different column.  Every column is nonempty.
    # On G+1 rows and columns, the largest literal gap run is exactly G.
    cases = merges = 0
    for left_gap in range(6):
        left = tuple(1 << j for j in range(left_gap + 1))
        assert maximum_gap_run(left, left_gap + 1) == left_gap
        assert anchor_count(left, left_gap + 1) == left_gap + 1
        for right_gap in range(6):
            right = tuple(1 << j for j in range(right_gap + 1))
            assert maximum_gap_run(right, right_gap + 1) == right_gap
            assert anchor_count(right, right_gap + 1) == right_gap + 1
            actual = raw_shapes(left, right, left_gap + 1, right_gap + 1)
            expected = delannoy(left_gap + 1, right_gap + 1)
            assert len(actual) == expected
            cases += 1
            merges += len(column_merges(len(left), len(right)))
    assert delannoy(5, 5) == 1683
    return {
        "sharp_pairs_GA_GB_0_through_5": cases,
        "literal_column_merges": merges,
        "G_equals_4_raw_shape_cap": delannoy(5, 5),
        "passed": True,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--report", type=Path, help="also save the JSON report to this path")
    args = parser.parse_args()
    report = {
        "status": "passed",
        "method": "literal row masks and all column merges; exact integer arithmetic",
        "exhaustive_identity": verify_exhaustive_identity(),
        "sentinels": verify_sentinels(),
        "window_and_gap_bounds": verify_window_and_gap_bounds(),
        "sharp_gap_caps": verify_sharp_gap_caps(),
        "limits": (
            "Finite independent checks only. No Lean compilation, asymptotic proof, "
            "historical-generator execution, or empirical dominance-pruning claim."
        ),
    }
    rendered = json.dumps(report, indent=2, sort_keys=True) + "\n"
    if args.report is not None:
        args.report.parent.mkdir(parents=True, exist_ok=True)
        args.report.write_text(rendered, encoding="utf-8")
    print(rendered, end="")


if __name__ == "__main__":
    main()
