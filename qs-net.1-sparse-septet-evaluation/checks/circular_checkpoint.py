#!/usr/bin/env python3
"""Finite ingredients for a CONDITIONAL circular-input runtime lower bound.

This is a research checkpoint, not the proof of the full lower bound.
See RESEARCH.md for the missing arbitrary-n and formalization bridges.
No Lean invocation is made.
"""
from itertools import combinations, permutations
from math import comb
from pathlib import Path
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "code"))
from sparse_septets import cycle_terms


def bits(xs):
    return sum(1 << x for x in xs)


def displays(column, a, b):
    return ((column & a == a and column & b == 0)
            or (column & a == 0 and column & b == b))


def circular_columns(n):
    # Each unoriented circular split has one consecutive side excluding 0.
    return [bits(range(i, j)) for i in range(1, n) for j in range(i + 1, n + 1)]


def main():
    columns = circular_columns(8)
    assert len(columns) == comb(8, 2)
    witnesses = []
    for t in combinations(range(8), 3):
        e = tuple(x for x in range(8) if x not in t)
        d = next((d for d in combinations(e, 4)
                  if all(displays(c, bits(t), bits(d))
                         == displays(c, bits(t), bits(e)) for c in columns)), None)
        assert d is not None
        witnesses.append({"triple": t, "five_side": e, "witness_quadruple": d})

    # The 7-term formula is a linear identity on every binary column,
    # for every one of its 144 within-side label orders.
    binary_checks = 0
    for column in range(1 << 7):
        target = 2 * displays(column, bits(range(3)), bits(range(3, 7)))
        for a, b, c in permutations(range(3)):
            for d, e, f, g in permutations(range(3, 7)):
                value = sum(sign * displays(column, bits(left), bits(right))
                            for (left, right), sign in cycle_terms(a, b, c, d, e, f, g))
                assert value == target
                binary_checks += 1

    # A strictly increasing relabeling pulls a linear interval back to
    # one of these convex patterns. This finite check verifies the final
    # 8-position pattern classification, not that arbitrary-n relabeling.
    full = (1 << 8) - 1
    convex = {0} | {bits(range(i, j)) for i in range(8) for j in range(i + 1, 9)}
    for pattern in convex:
        assert pattern in (0, full) or pattern in columns or (full ^ pattern) in columns

    # Conditional work count: assuming all positive circular full splits
    # survive, each contributes all of its 4|4 restrictions to the loops.
    counts = []
    for n in (8, 9, 10, 11):
        twice_stage = n * sum(comb(a, 4) * comb(n - a, 4) for a in range(4, n - 3))
        assert twice_stage == n * comb(n + 1, 9)
        stages = sum(k * comb(k + 1, 9) // 2 for k in range(9, n + 1))
        assert stages == 4 * comb(n + 2, 10) + 5 * comb(n + 2, 11) - 4
        counts.append({"taxa": n, "conditional_positive_stage_calls": twice_stage // 2,
                       "conditional_calls_from_stage_9": stages})

    result = {"status": "finite ingredients passed; global lower bound remains a checkpoint",
              "binary_column_linear_identity_checks": binary_checks,
              "eight_taxon_triples_with_uniform_four_subset_witness": len(witnesses),
              "convex_eight_position_patterns": len(convex),
              "conditional_counts": counts, "witnesses": witnesses}
    destination = ROOT / "checks" / "circular_checkpoint_results.json"
    destination.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({k: v for k, v in result.items() if k != "witnesses"}, indent=2))


if __name__ == "__main__":
    main()
