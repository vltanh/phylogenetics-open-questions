#!/usr/bin/env python3
"""Independent path enumeration and regression checks on synthetic profiles."""

from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from profile_gotoh import (
    LEFT, MATCH, RIGHT, Profile, align_profiles, final_layer_upper,
)


def all_legal_paths(m, n):
    if m == n == 0:
        return [()]
    paths = []
    for length in range(max(m, n), m + n + 1):
        for moves in product((MATCH, LEFT, RIGHT), repeat=length):
            if moves.count(MATCH) + moves.count(LEFT) != m:
                continue
            if moves.count(MATCH) + moves.count(RIGHT) != n:
                continue
            if any({x, y} == {LEFT, RIGHT} for x, y in zip(moves, moves[1:])):
                continue
            paths.append(moves)
    return paths


def exact_path_score(path, scores, opening, extension):
    i = j = 0
    score = 0
    runs = []
    for move in path:
        if move == MATCH:
            score += scores[i, j]
            runs.append([MATCH, 1])
            i += 1
            j += 1
        else:
            if runs and runs[-1][0] == move:
                runs[-1][1] += 1
            else:
                runs.append([move, 1])
            if move == LEFT:
                i += 1
            else:
                j += 1
    return score + sum(opening + (length - 1) * extension
                       for move, length in runs if move != MATCH)


def singleton(start, length):
    return Profile.from_rows([[(start + k,) for k in range(length)]])


def compare(a, b, raw_scores, g, e, slack, paths):
    exact = {(i, j): a.confidence(i) * b.confidence(j) * s
             for (i, j), s in raw_scores.items()}
    left = {column.mean(): i for i, column in enumerate(a.columns)}
    right = {column.mean(): j for j, column in enumerate(b.columns)}

    def score(x, y):
        return raw_scores[left[x], right[y]]

    def upper(x, y):
        return score(x, y) + slack[left[x], right[y]]

    eager = align_profiles(a, b, score, g, e)
    lazy = align_profiles(a, b, score, g, e, upper)
    best = min(paths, key=lambda path: (-exact_path_score(path, exact, g, e),
                                       tuple(reversed(path))))
    assert eager.path == lazy.path == best
    assert eager.score == lazy.score == exact_path_score(best, exact, g, e)
    assert lazy.score_evaluations <= eager.score_evaluations == len(raw_scores)
    assert lazy.dp_passes <= lazy.score_evaluations + 1
    assert eager.profile == lazy.profile == Profile.from_rows(eager.profile.rows)
    for old, new in zip(a.rows + b.rows, eager.profile.rows):
        assert tuple(v for v in old if v is not None) == tuple(v for v in new if v is not None)
    return lazy


def projected_score(a, b, moves, opening, extension):
    ai = bi = 0
    visible = []
    for move in moves:
        occupied_a = a[ai] if move != RIGHT else 0
        occupied_b = b[bi] if move != LEFT else 0
        ai += move != RIGHT
        bi += move != LEFT
        if occupied_a or occupied_b:
            visible.append(MATCH if occupied_a and occupied_b else LEFT if occupied_a else RIGHT)
    return sum(extension if index and visible[index - 1] == move else opening
               for index, move in enumerate(visible) if move != MATCH)


def main():
    case_count = 0
    for m, n in ((0, 0), (0, 3), (3, 0), (1, 1), (2, 2), (2, 3), (3, 2)):
        a, b = singleton(0, m), singleton(50, n)
        pairs = list(product(range(m), range(n)))
        paths = all_legal_paths(m, n)
        for entries in product((-2, 0, 2), repeat=len(pairs)):
            scores = dict(zip(pairs, entries))
            slack = {(i, j): abs(1 - i - j) for i, j in pairs}
            for g, e in ((-4, -1), (0, 0), (1, -2)):
                compare(a, b, scores, g, e, slack, paths)
                case_count += 1

    rng = random.Random(762026)
    a = Profile.from_rows([[(1,), None, (4,), (8,)], [None, (2,), (6,), (9,)]])
    b = Profile.from_rows([[(12,), (30,), None, (44,)], [None, (35,), (25,), (48,)]])
    pairs = list(product(range(4), repeat=2))
    paths = all_legal_paths(4, 4)
    for _ in range(400):
        scores = {p: Q(rng.randint(-10, 10), 5) for p in pairs}
        slack = {p: Q(rng.randint(0, 10), 7) for p in pairs}
        compare(a, b, scores, Q(-6, 5), Q(-1, 7), slack, paths)
        case_count += 1

    # With a tight common bound and expensive gaps, only diagonal calls are required.
    a, b = singleton(0, 20), singleton(50, 20)
    lazy = align_profiles(a, b, lambda x, y: 1, -5, -1, lambda x, y: 1)
    assert (lazy.score, lazy.score_evaluations, lazy.dp_passes) == (20, 20, 1)

    # The confidence floor matters on the singleton slice.
    a = Profile.from_rows([[(7,), None], [None, (13,)], [None, (13,)],
                           [None, (13,)], [None, (13,)]])
    b = singleton(0, 2)
    native = align_profiles(a, b, lambda x, y: x[0] + y[0], -100, -100)
    assert native.path == (MATCH, MATCH)
    assert native.score == Q(3, 10) * 7 + Q(4, 5) * 14

    left_masks, right_masks = ((1, 0, 0), (1, 1, 1)), ((1, 0, 1), (1, 1, 1))
    for g, e in ((-5, -2), (-5, -5), (1, 3)):
        charges = []
        for prefix in ((LEFT, MATCH, MATCH), (MATCH, LEFT, MATCH)):
            charges.append(sum(projected_score(a, b, prefix + (RIGHT,), g, e)
                               - projected_score(a, b, prefix, g, e)
                               for a in left_masks for b in right_masks))
        assert charges == [2 * e + 2 * g, e + 3 * g]

    # Width two, unit scales, integer version of sqrt(h-1) is exact here.
    assert final_layer_upper((1, 1), (0, 1), ((2, 1), (1, -4)),
                             (2, 3), (2, -1), -2) == 14

    try:
        align_profiles(singleton(0, 1), singleton(50, 1),
                       lambda x, y: 1, -2, -1, lambda x, y: 0)
    except ValueError as error:
        assert "bound violation" in str(error)
    else:
        raise AssertionError("expected bound violation")

    print(f"PASS: {case_count} exhaustive-path comparisons; singleton floor, selective scoring, "
          "summary updates, last-layer bound, and projected gap witness")


if __name__ == "__main__":
    main()
