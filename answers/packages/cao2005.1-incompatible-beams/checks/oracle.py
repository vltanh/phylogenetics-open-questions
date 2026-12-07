"""Check the synthetic witness by enumerating residue matchings and column maps."""

from itertools import combinations, product
from math import comb
import random

from verify import optimal_pairs


ROWS = ("AAKQLWAA", "LWKQCCCC", "GGGGLWKQ", "CCCCKQLWGGGG")
PAIRS = ((0, 1), (0, 2), (2, 3), (1, 3))
EXPECTED = (((2, 2, "K"), (3, 3, "Q")),
            ((4, 4, "L"), (5, 5, "W")),
            ((0, 8, "G"), (1, 9, "G"), (2, 10, "G"), (3, 11, "G")),
            ((4, 0, "C"), (5, 1, "C"), (6, 2, "C"), (7, 3, "C")))


def residue_matchings(a, b, scoring):
    """Enumerate increasing paired coordinates and count their gap interleavings."""
    match, mismatch, gap = scoring
    best, count, exact_matches = None, 0, set()
    for paired in range(min(len(a), len(b)) + 1):
        for left, right in product(combinations(range(len(a)), paired),
                                   combinations(range(len(b)), paired)):
            exact = {(i, j, a[i]) for i, j in zip(left, right) if a[i] == b[j]}
            score = (len(exact) * match + (paired - len(exact)) * mismatch
                     + (len(a) + len(b) - 2 * paired) * gap)
            if best is not None and score < best:
                continue
            ways = 1
            left_ends = (-1, *left, len(a))
            right_ends = (-1, *right, len(b))
            for a0, a1, b0, b1 in zip(left_ends, left_ends[1:], right_ends, right_ends[1:]):
                n, m = a1 - a0 - 1, b1 - b0 - 1
                ways *= comb(n + m, n)
            if best is None or score > best:
                best, count, exact_matches = score, ways, exact
            else:
                count += ways
                exact_matches.update(exact)
    return best, count, exact_matches


def distinct_columns():
    columns = []
    for word, center in (("KQ", 2), ("LW", 4)):
        match_starts = [
            [j for j in range(len(row)) if row[j:j + len(word)] == word and abs(j - center) <= 5]
            for row in ROWS
        ]
        (starts,) = product(*match_starts)
        width = max(starts)
        maps = [tuple(range(width - start, width - start + len(row)))
                for row, start in zip(ROWS, starts)]
        assert {col[start] for col, start in zip(maps, starts)} == {width}
        columns.append((starts, maps))
    (a, amaps), (b, bmaps) = columns
    assert (a[0] < b[0], a[1] > b[1]) == (True, True)
    assert len({col[start] for col, start in zip(amaps, b)}) > 1
    assert len({col[start] for col, start in zip(bmaps, a)}) > 1


def main():
    for scoring in ((8, -5, -3), (5, 0, -1), (9, 0, -1)):
        for (i, j), matches in zip(PAIRS, EXPECTED):
            a, b = ROWS[i], ROWS[j]
            score, count, exact = residue_matchings(a, b, scoring)
            checked_score, checked_count, checked_matches, _ = optimal_pairs(a, b, *scoring)
            assert (score, count, {(i, j) for i, j, _ in exact}) == (
                checked_score, checked_count, checked_matches
            )
            if scoring == (5, 0, -1):
                continue
            assert count == 1 and exact == set(matches)
    rng = random.Random(1320)
    for scoring in ((8, -5, -3), (2, -2, -1), (0, 0, 0), (1, -3, 0)):
        for _ in range(30):
            a, b = ("".join(rng.choices("AB", k=rng.randrange(5))) for _ in range(2))
            score, count, exact = residue_matchings(a, b, scoring)
            s, n, steps, _ = optimal_pairs(a, b, *scoring)
            assert (score, count, {(i, j) for i, j, _ in exact}) == (s, n, steps)
    distinct_columns()
    print("Independent residue matching and beam-column checks passed.")


if __name__ == "__main__":
    main()
