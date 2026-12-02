"""Exact checks of the optimizer against direct feasible-interval enumeration."""
from fractions import Fraction
from itertools import product
from random import Random

from terminal_trim import (
    low_scoring_marks,
    optimal_cut,
    profile_scores,
    rank_pvalue,
    trim_columns,
    trim_rows,
)


def direct_cut(gains, rows, minima, left_cap, right_floor, costs):
    n = len(gains)
    feasible = []
    for left in range(left_cap + 1):
        for right in range(max(left, right_floor), n + 1):
            if any(sum(row[left:right]) < k for row, k in zip(rows, minima)):
                continue
            score = sum(gains[:left] + gains[right:])
            score -= (costs[0] if left else 0) + (costs[1] if right < n else 0)
            feasible.append((left, right, score))
    return sorted(feasible, key=lambda c: (-c[2], c[0] - c[1], c[0]))[0]


def check_cut(gains, rows, minima, left_cap, right_floor, costs):
    actual = optimal_cut(
        gains, rows, minima, left_cap=left_cap, right_floor=right_floor, costs=costs
    )
    assert actual == direct_cut(gains, rows, minima, left_cap, right_floor, costs)
    left, right, score = actual
    if left:
        assert sum(gains[:left]) > costs[0]
    if right < len(gains):
        assert sum(gains[right:]) > costs[1]
    if score == 0:
        assert (left, right) == (0, len(gains))


def main():
    exact_cases = 0
    for n in range(5):
        for gains in product((-1, 0, 1), repeat=n):
            for row in product((False, True), repeat=n):
                for minimum in range(sum(row) + 1):
                    check_cut(gains, [row], [minimum], n, 0, (0, 0))
                    exact_cases += 1

    rng = Random(1997)
    for _ in range(5000):
        n = rng.randrange(12)
        rows = [[bool(rng.randrange(2)) for _ in range(n)] for _ in range(rng.randrange(6))]
        minima = [rng.randrange(sum(row) + 1) for row in rows]
        gains = [Fraction(rng.randrange(-6, 7), rng.randrange(1, 7)) for _ in range(n)]
        a, b = rng.randrange(n + 1), rng.randrange(n + 1)
        costs = [Fraction(rng.randrange(4), 2) for _ in range(2)]
        check_cut(gains, rows, minima, a, b, costs)
        exact_cases += 1

    assert low_scoring_marks([-4, 2, -4, 0, None, 0, -1, 3]) == [
        True, True, True, False, False, False, True, False
    ]
    assert low_scoring_marks([-4, None, 2, 3]) == [True, False, False, False]
    example = ["DAAAC-", "WAAACW", "WAAACW"]
    matrix = {(a, b): 3 if a == b else -2 for a, b in product("DACW", repeat=2)}
    scores = profile_scores(example, [1, 1, 1], matrix)
    assert [row[0] for row in scores] == [-2, Fraction(1, 2), Fraction(1, 2)]
    marks = [low_scoring_marks(row) for row in scores]
    assert marks == [[True, False, False, False, False, False], [False] * 6, [False] * 6]
    assert trim_rows(example, marks, [4, 4, 4], threshold="1/2")[0] == ["-AAAC-", *example[1:]]
    assert trim_columns(example, marks, [4, 4, 4], [1] * 3, threshold="1/2")[0] == example

    rank_cases = 0
    for k in range(1, 8):
        for scores in product(range(3), repeat=k):
            numerators = [
                k * rank_pvalue(score, scores[:i] + scores[i + 1:])
                for i, score in enumerate(scores)
            ]
            for h in range(k + 1):
                assert sum(rank <= h for rank in numerators) <= h
                rank_cases += 1
    print(f"{exact_cases:,} exact cut comparisons and {rank_cases:,} rank checks passed")


if __name__ == "__main__":
    main()
