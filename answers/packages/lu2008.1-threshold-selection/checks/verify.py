"""Exact synthetic matrix and local-alignment checks."""

from fractions import Fraction as F
from itertools import combinations, product
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "code"))
from pool import eager_threshold, greedy_cover, lazy_threshold


class Oracle:
    def __init__(self, matrix):
        self.matrix = matrix
        self.calls = []

    def __call__(self, candidate, pivot):
        assert candidate != pivot
        self.calls.append(tuple(sorted((candidate, pivot))))
        return self.matrix[candidate][pivot]


def arbitrary_matrices():
    count = 0
    choices = (0, F(1, 2), 1)
    slots = [(u, v) for u in range(3) for v in range(3) if u != v]
    for values in product(choices, repeat=len(slots)):
        matrix = [[0] * 3 for _ in range(3)]
        for (u, v), value in zip(slots, values):
            matrix[u][v] = value
        for initial in product(choices, repeat=3):
            eager, lazy = Oracle(matrix), Oracle(matrix)
            selected = lazy_threshold(initial, lazy, F(1, 2))
            assert selected == eager_threshold(initial, eager, F(1, 2))
            assert len(lazy.calls) == len(set(lazy.calls))
            assert len(lazy.calls) <= sum(range(3 - len(selected), 3))
            count += 1
    rng = Random(305)
    for m in range(4, 40):
        for _ in range(10):
            matrix = [[rng.randrange(8) for _ in range(m)] for _ in range(m)]
            initial = [rng.randrange(8) for _ in range(m)]
            eager, lazy = Oracle(matrix), Oracle(matrix)
            selected = lazy_threshold(initial, lazy, 3)
            assert selected == eager_threshold(initial, eager, 3)
            assert len(lazy.calls) <= sum(range(m - len(selected), m))
            count += 1
    print(f"{count} asymmetric/tied matrices reproduce the exact eager choices")


def make_symmetric(m):
    return [[int(i != j) for j in range(m)] for i in range(m)]


def adversarial_bound():
    count = 0
    cutoff = F(1, 4)
    for m in range(1, 12):
        for k in range(1, m + 1):
            levels = [cutoff + F(2 * k - i, 4 * k) for i in range(2 * k)] + [F(1, 8)]
            initial = levels[:-1:2] + [levels[1]] * (m - k)
            matrix = make_symmetric(m)
            for i in range(k):
                for u in range(k, m):
                    matrix[i][u] = matrix[u][i] = levels[2 * i + 3] if i < k - 1 else levels[-1]
            scored = Oracle(matrix)
            base = lazy_threshold(initial, scored, cutoff)
            assert base == list(range(k))
            assert len(scored.calls) == k * (m - k) + k * (k - 1) // 2
            for i in range(k):
                for j in range(i + 1, m):
                    before = matrix[i][j]
                    matrix[i][j] = matrix[j][i] = 0 if j < k else 1
                    assert eager_threshold(initial, Oracle(matrix), cutoff) != base
                    matrix[i][j] = matrix[j][i] = before
                    count += 1
    print(f"{count} single unqueried-pair changes certify the sharp query bound")


def easy_family():
    for k, m in [(1, 8), (2, 10), (10, 500), (20, 80), (5, 5)]:
        matrix = make_symmetric(m)
        for u in range(k, m):
            matrix[u][k - 1] = matrix[k - 1][u] = 0
        initial = [1 - F(i + 1, 4 * k) for i in range(k)] + [F(1, 2)] * (m - k)
        eager, lazy = Oracle(matrix), Oracle(matrix)
        assert eager_threshold(initial, eager, F(1, 4)) == lazy_threshold(initial, lazy, F(1, 4))
        assert len(eager.calls) == k * (m - k) + k * (k - 1) // 2
        assert len(lazy.calls) == m - k + k * (k - 1) // 2
    matrix = ((0, 1, 0), (1, 0, 1), (0, 1, 0))
    eager, lazy = Oracle(matrix), Oracle(matrix)
    initial = [1, F(9, 10), F(3, 5)]
    assert eager_threshold(initial, eager, F(1, 2)) == lazy_threshold(initial, lazy, F(1, 2))
    assert (len(eager.calls), len(lazy.calls)) == (2, 3)
    print("Verified five lazy query savings families and an instance favoring eager updates")


# BLOSUM62 and BLOSUM50 entries on the seven symbols in the synthetic witness.
SYMBOLS = "AFILVWY"
ROWS_62 = (
    (4, -2, -1, -1, 0, -3, -2),
    (-2, 6, 0, 0, -1, 1, 3),
    (-1, 0, 4, 2, 3, -3, -1),
    (-1, 0, 2, 4, 1, -2, -1),
    (0, -1, 3, 1, 4, -3, -1),
    (-3, 1, -3, -2, -3, 11, 2),
    (-2, 3, -1, -1, -1, 2, 7),
)
ROWS_50 = (
    (5, -3, -1, -2, 0, -3, -2),
    (-3, 8, 0, 1, -1, 1, 4),
    (-1, 0, 5, 2, 4, -3, -1),
    (-2, 1, 2, 5, 1, -2, -1),
    (0, -1, 4, 1, 5, -3, -1),
    (-3, 1, -3, -2, -3, 15, 2),
    (-2, 4, -1, -1, -1, 2, 8),
)
SCORING_TABLES = {
    matrix: {(a, b): values[i][j]
             for i, a in enumerate(SYMBOLS) for j, b in enumerate(SYMBOLS)}
    for matrix, values in ((62, ROWS_62), (50, ROWS_50))
}


def local_align(a, b, opening=11, extension=1, matrix=62):
    """Smith–Waterman score and one optimal identity, with affine gap penalties."""
    zero = (0, 0, 0)
    invalid = (-(len(a) + len(b)) * (opening + extension + 12), 0, 0)
    prior = [zero] * (len(b) + 1)
    prior_deletions = [invalid] * (len(b) + 1)
    best = zero

    def extend(current, score, match=0):
        return current[0] + score, current[1] + match, current[2] + 1

    for x in a:
        current = [zero]
        deletions = [invalid]
        insertion = invalid
        for j, y in enumerate(b, 1):
            deletion = max(extend(prior[j], -opening),
                           extend(prior_deletions[j], -extension))
            insertion = max(extend(current[j - 1], -opening),
                            extend(insertion, -extension))
            aligned = extend(prior[j - 1], SCORING_TABLES[matrix][x, y], int(x == y))
            here = max(zero, deletion, insertion, aligned)
            current.append(here if here[0] > 0 else zero)
            deletions.append(deletion)
            best = max(best, current[-1])
        prior, prior_deletions = current, deletions
    score, matches, length = best
    return score, F(matches, length) if length else F(0)


def lcs_length(a, b):
    previous = [0] * (len(b) + 1)
    for x in a:
        current = [0]
        for j, y in enumerate(b, 1):
            current.append(previous[j - 1] + 1 if x == y else max(previous[j], current[-1]))
        previous = current
    return previous[-1]


def local_witness():
    for length in (6, 10, 16):
        x = "I" * length + "W" * length
        b = "W" * length + "I" * length + "V" * length
        z = "V" * length + "Y" * length
        seeds = ["L" * length + "A", "F" * length + "A"]
        for matrix, wscore, vscore in ((62, 11, 4), (50, 15, 5)):
            for opening, extension in ((11, 1), (8, 1), (3, 2)):
                assert local_align(x, b, opening, extension, matrix) == (wscore * length, 1)
                assert local_align(b, z, opening, extension, matrix) == (vscore * length, 1)
                assert local_align(x, z, opening, extension, matrix)[1] == 0
        for u, v in combinations((x, b, z), 2):
            assert 2 * lcs_length(u, v) <= min(len(u), len(v))
        pool = (x, b, z)
        for seed, candidate in product(seeds, pool):
            score, ident = local_align(seed, candidate)
            assert score > 0 and ident == 0

        def distance(i, j):
            return 1 - local_align(pool[i], pool[j])[1]

        assert lazy_threshold([1] * 3, distance, F(1, 2)) == [0, 2]
        assert greedy_cover([1] * 3, distance, F(1, 2)) == [1]
    print("18 local BLOSUM50/62 witnesses violate the triangle inequality and the greedy count bound")


if __name__ == "__main__":
    arbitrary_matrices()
    adversarial_bound()
    easy_family()
    local_witness()
