#!/usr/bin/env python3
"""Independent Wagner–Fischer oracle checks; this does not execute Lean."""
from functools import lru_cache
from itertools import product
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
from indel_acs import Anchor, PairIndex, anchor_intervals, extension_reaches, interval_profile, indel_profile


@lru_cache(None)
def edit_matrix(x: str, y: str):
    d = [list(range(len(y) + 1))]
    for i, a in enumerate(x, 1):
        row = [i]
        for j, b in enumerate(y, 1):
            row.append(min(row[-1] + 1, d[-1][j] + 1, d[-1][j - 1] + (a != b)))
        d.append(row)
    return tuple(map(tuple, d))


def ed(x, y):
    return edit_matrix(x, y)[-1][-1]


def lcp(x, y):
    for i, (a, b) in enumerate(zip(x, y)):
        if a != b:
            return i
    return min(len(x), len(y))


def literal_anchors(x, y):
    for a in range(len(x) + 1):
        for b in range(len(y) + 1):
            for h in range(lcp(x[a:], y[b:]) + 1):
                yield Anchor(a, b, h)


def anchored_oracle(x, y, anchor, k, mismatch_only=False):
    """Enumerate all legal source and target endpoint choices independently."""
    a, b, h = anchor.source, anchor.target, anchor.length
    left = []
    for lx in range(a + 1):
        if mismatch_only:
            left.append(sum(c != d for c, d in zip(x[a-lx:a], y[b-lx:b])) if lx <= b else k + 1)
        else:
            left.append(min(ed(x[a-lx:a], y[b-ly:b]) for ly in range(b + 1)))
    right = []
    for rx in range(len(x) - a - h + 1):
        if mismatch_only:
            right.append(sum(c != d for c, d in zip(x[a+h:a+h+rx], y[b+h:b+h+rx]))
                         if rx <= len(y) - b - h else k + 1)
        else:
            right.append(min(ed(x[a+h:a+h+rx], y[b+h:b+h+ry])
                             for ry in range(len(y) - b - h + 1)))
    intervals = [(a-lx, a+h+rx) for lx, lc in enumerate(left)
                 for rx, rc in enumerate(right) if lc + rc <= k]
    # Independent direct containment evaluation, without the sweep.
    return [max((max(0, r-i) for l, r in intervals if l <= i), default=0)
            for i in range(len(x))]


def global_oracle(x, y, k):
    return [max((r-i for r in range(i, len(x)+1)
                 if any(ed(x[i:r], y[a:b]) <= k
                        for a in range(len(y)+1) for b in range(a, len(y)+1))), default=0)
            for i in range(len(x))]


def main():
    words = ["".join(p) for n in range(5) for p in product("AB", repeat=n)]
    counts = {"string_pairs": 0, "frontier_states": 0, "anchors": 0,
              "anchor_budget_profiles": 0, "source_profile_entries": 0,
              "heuristic_budget_profiles": 0, "tight_families": 0}
    for x in words:
        for y in words:
            counts["string_pairs"] += 1
            pair = PairIndex(x, y)
            matrix = edit_matrix(x, y)
            _, fronts = extension_reaches(len(x), len(y), 3,
                pair.bounded_lce(0, 0, len(x), len(y)), keep_fronts=True)
            for e, front in enumerate(fronts):
                expected = {}
                for i, row in enumerate(matrix):
                    for j, distance in enumerate(row):
                        if distance <= e:
                            expected[i-j] = max(expected.get(i-j, -1), i)
                assert front == expected, ("frontier", x, y, e, front, expected)
                counts["frontier_states"] += len(expected)
            chosen = pair.longest_anchors()
            for anchor in chosen:
                expected = max((lcp(x[anchor.source:], y[j:]) for j in range(len(y))), default=0)
                assert anchor.length == expected, ("anchor", x, y, anchor, expected)
            for anchor in literal_anchors(x, y):
                counts["anchors"] += 1
                for k in range(4):
                    got = interval_profile(len(x), anchor_intervals(pair, anchor, k))
                    expected = anchored_oracle(x, y, anchor, k)
                    assert got == expected, ("closure", x, y, anchor, k, got, expected)
                    mismatch = anchored_oracle(x, y, anchor, k, mismatch_only=True)
                    assert all(a >= b for a, b in zip(got, mismatch))
                    counts["anchor_budget_profiles"] += 1
                    counts["source_profile_entries"] += len(got)
            for k in range(4):
                got = indel_profile(x, y, k)["profile"]
                expected = [max((anchored_oracle(x, y, a, k)[i] for a in chosen), default=0)
                            for i in range(len(x))]
                global_best = global_oracle(x, y, k)
                assert got == expected
                assert all(a <= b for a, b in zip(got, global_best))
                if k == 0:
                    assert got == global_best
                counts["heuristic_budget_profiles"] += 1
    # The sharp construction needs one distinct endpoint for each of k+1 starts.
    for k in range(13):
        x, y = "B" * k + "A" + "B" * k, "A"
        anchor = Anchor(k, 0, 1)
        pair = PairIndex(x, y)
        intervals = anchor_intervals(pair, anchor, k)
        profile = interval_profile(len(x), intervals)
        assert len(set(intervals)) == k + 1
        assert profile[:k+1] == [k+1] * (k+1)
        for removed in range(k + 1):
            reduced = interval_profile(len(x), intervals[:removed] + intervals[removed+1:])
            assert reduced != profile
        counts["tight_families"] += 1
    # Long one-sided overhangs exercise clipping and asymmetric end boundaries.
    boundary = [("A" * 35, "", 8), ("", "B" * 35, 8),
                ("AB" * 15, "A", 11), ("ABACABAD", "ABZZZACABAD", 3),
                ("ABZZZACABAD", "ABACABAD", 3)]
    for x, y, k in boundary:
        pair = PairIndex(x, y)
        got = extension_reaches(len(x), len(y), k, pair.bounded_lce(0, 0, len(x), len(y)))
        d = edit_matrix(x, y)
        assert got == [max(i for i, row in enumerate(d) if min(row) <= e) for e in range(k+1)]
    result = {"status": "PASS", "scope": "Independent exhaustive checks, not a Lean compilation",
              "alphabet": "AB", "maximum_exhaustive_length": 4,
              "budgets": [0, 1, 2, 3], "counts": counts,
              "asymmetric_boundary_cases": len(boundary)}
    (ROOT / "checks" / "results.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
