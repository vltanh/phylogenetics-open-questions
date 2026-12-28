"""Check the exact dynamic program against all 23,917 toy alignments."""

from collections import defaultdict
from fractions import Fraction
from itertools import combinations, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "diagnostic"))
from radius import anchored_profile, profile_box, ratio_table, site_mass

REFERENCE = ("AC", "AC", "CA", "CA")
FIT = (Fraction(1, 2),) * 5


def all_alignments(raw, positions=(0, 0, 0, 0)):
    if all(p == len(r) for r, p in zip(raw, positions)):
        yield ()
        return
    available = [i for i, row in enumerate(raw) if positions[i] < len(row)]
    for size in range(1, len(available) + 1):
        for consumed in combinations(available, size):
            pattern = "".join(row[p] if i in consumed else "-"
                              for i, (row, p) in enumerate(zip(raw, positions)))
            new = tuple(p + (i in consumed) for i, p in enumerate(positions))
            for suffix in all_alignments(raw, new):
                yield (pattern, *suffix)


def homologies(cols):
    offsets = [0] * 4
    ret = set()
    for pattern in cols:
        residues = [(i, offsets[i]) for i, letter in enumerate(pattern) if letter != "-"]
        ret.update(combinations(residues, 2))
        for i, _ in residues:
            offsets[i] += 1
    return ret


def multiply(column_scores, path):
    value = Fraction(1)
    for col in path:
        value *= column_scores[col]
    return value


def exhaustive_check():
    scores = ratio_table(REFERENCE, 0, FIT, 1, FIT)
    original = homologies(list(map("".join, zip(*REFERENCE))))
    cap = 12
    ground = defaultdict(Fraction)
    count = 0
    for path in all_alignments(REFERENCE):
        count += 1
        pairs = homologies(path)
        key = len(original - pairs), len(pairs - original)
        ground[key] = max(ground[key], multiply(scores, path))
    assert count == 23917
    dp = anchored_profile(REFERENCE, scores, cap, cap)
    assert {k: s for k, (s, _) in dp.items()} == ground
    for (loss, false), (score, path) in dp.items():
        pairs = homologies(path)
        assert len(original - pairs) == loss
        assert len(pairs - original) == false
        assert multiply(scores, path) == score
    expected = (
        "121/961", "121/961", "121/961", "7/31", "11/31", "11/31",
        "7/11", "1", "31/11", "31/11", "31/11", "31/11", "31/11",
    )
    for b, want in enumerate(expected):
        got = max(s for (l, _), (s, _) in dp.items() if l <= b)
        assert got == Fraction(want)
    for b in (0, 1, 3):
        constrained = anchored_profile(REFERENCE, scores, 12, b)
        assert {k: s for k, (s, _) in constrained.items()} == {
            k: score for k, score in ground.items() if k[1] <= b
        }


def continuous_check():
    anchor = (Fraction(7, 8),) * 4 + (Fraction(1, 4),)
    for rival in (1, 2):
        low, upper, path, parameters = profile_box(REFERENCE, 0, anchor, rival, 5, None, (), 7)
        scores = ratio_table(REFERENCE, 0, anchor, rival, parameters)
        assert multiply(scores, path) == low
        assert upper == Fraction(8388608, 11057867)
        assert upper < 1

    original = homologies(list(map("".join, zip(*REFERENCE))))
    tie = ("---C", "AACA", "CCA-")
    reverse = ("-AC-", "ACAC", "C--A")
    assert len(original - homologies(tie)) == 6
    assert len(original - homologies(reverse)) == 8
    assert tuple("".join(r).replace("-", "") for r in zip(*tie)) == REFERENCE
    assert tuple("".join(r).replace("-", "") for r in zip(*reverse)) == REFERENCE
    tie_q = tuple(Fraction(v) for v in (1, 1, 0, 1, 1))
    rev_q = tuple(Fraction(v) for v in (1, 1, 1, 1, 0))
    assert all(multiply({c: site_mass(split, tie_q, c) for c in tie}, tie) == Fraction(1, 1024)
               for split in (0, 1, 2))
    assert multiply({c: site_mass(1, rev_q, c) for c in reverse}, reverse) == Fraction(1, 4096)
    for rival in (0, 2):
        maximum = max(site_mass(rival, q, "ACAC")
                      for q in product((Fraction(0), Fraction(1)), repeat=5))
        assert maximum == Fraction(1, 64)


def anchored_check():
    scores = ratio_table(REFERENCE, 0, FIT, 1, FIT)
    unpadded = anchored_profile(REFERENCE, scores, 12, 12)
    # Padding on both sides of the two-site window must not change its chart.
    ref = tuple("G" + row + "T" for row in REFERENCE)
    scores = ratio_table(ref, 0, FIT, 1, FIT)
    padded = anchored_profile(ref, scores, 12, 12, (0, 3))
    assert {k: s for k, (s, _) in padded.items()} == {k: s for k, (s, _) in unpadded.items()}
    assert all(path[0] == "GGGG" and path[-1] == "TTTT" for _, path in padded.values())
    # Two uncertain windows separated by one anchor, identical in the two models.
    ref = tuple(row + "G" + row for row in REFERENCE)
    scores = ratio_table(ref, 0, FIT, 1, FIT)
    chart = anchored_profile(ref, scores, 12, 12, (2,))
    assert chart[0, 0][0] == unpadded[0, 0][0] ** 2
    assert chart[12, 0][0] > 0


if __name__ == "__main__":
    exhaustive_check()
    continuous_check()
    anchored_check()
    print("Verified all 23,917 alignments, budget witnesses, both profiled-rival bounds,")
    print("and forced-window compositions.")
