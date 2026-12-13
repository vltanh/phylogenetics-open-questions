#!/usr/bin/env python3
"""Compare cached insertion with exhaustive oriented split scoring."""

from fractions import Fraction as F
from itertools import combinations, product
from random import Random


def score(matrix, left, right, t):
    return min(
        ((1 + t) * (matrix[a][c] - matrix[a][b])
         + (1 - t) * (matrix[b][d] - matrix[c][d])) / 2
        for a, b, c, d in product(left, left, right, right)
    )


def gap(matrix, left, right):
    external = min(matrix[a][c] for a, c in product(left, right))
    internal = max(matrix[a][b] for a, b in product(left, left))
    return external - internal


def exhaustive(matrix, t, global_gap=False):
    taxa = frozenset(range(len(matrix)))
    out = {}
    for size in range(1, len(matrix)):
        for members in combinations(sorted(taxa), size):
            left = frozenset(members)
            right = taxa - left
            if global_gap:
                value = (1-t) * score(matrix, left, right, F(0)) + t * gap(matrix, left, right)
            else:
                value = score(matrix, left, right, t)
            if value > 0:
                out[left] = value
    return out


def table_entry(matrix, left, right, b, c):
    return (
        min(matrix[a][c] - matrix[a][b] for a in left),
        min(matrix[b][d] - matrix[c][d] for d in right),
    )


def insert_in_table(matrix, old, left, right, new, enters_left):
    table = {}
    for b, c in product(left, right):
        if (b, c) not in old:
            table[b, c] = table_entry(matrix, left, right, b, c)
        else:
            u, v = old[b, c]
            if enters_left:
                u = min(u, matrix[new][c] - matrix[new][b])
            else:
                v = min(v, matrix[b][new] - matrix[c][new])
            table[b, c] = u, v
    return table


def incremental(matrix, t, global_gap=False):
    tables = {}
    scores = {}
    for new in range(1, len(matrix)):
        old_taxa = frozenset(range(new))
        taxa = old_taxa | {new}
        current = {
            left: {(b, c): table_entry(matrix, left, taxa - left, b, c)
                   for b, c in product(left, taxa - left)}
            for left in (old_taxa, frozenset({new}))
        }
        for left, table in tables.items():
            right = old_taxa - left
            current[left | {new}] = insert_in_table(
                matrix, table, left | {new}, right, new, True)
            current[left] = insert_in_table(
                matrix, table, left, right | {new}, new, False)
        if global_gap:
            scores = {
                left: (1-t) * min((u + v) / F(2) for u, v in table.values())
                      + t * gap(matrix, left, taxa - left)
                for left, table in current.items()
            }
        else:
            scores = {
                left: min(((1 + t) * u + (1 - t) * v) / 2 for u, v in table.values())
                for left, table in current.items()
            }
        scores = {left: weight for left, weight in scores.items() if weight > 0}
        tables = {left: current[left] for left in scores}
    return scores


def reconstructed(size, weights, t):
    point = [sum(weight for side, weight in weights.items() if x in side)
             for x in range(size)]
    height = max(point)
    return tuple(tuple(
        0 if x == y else (1 - t) * (point[x] + point[y]) / 2 + t * height
        - sum(weight for side, weight in weights.items() if x in side and y in side)
        for y in range(size)) for x in range(size))


def four_point(matrix):
    for a, b, c, d in product(range(len(matrix)), repeat=4):
        if matrix[a][b] + matrix[c][d] > max(
            matrix[a][c] + matrix[b][d], matrix[a][d] + matrix[b][c]
        ):
            return False
    return True


def ultrametric(matrix):
    return all(matrix[a][b] <= max(matrix[a][c], matrix[b][c])
               for a, b, c in product(range(len(matrix)), repeat=3))


def check_case(matrix, t, global_gap=False):
    n = len(matrix)
    taxa = frozenset(range(n))
    weights = exhaustive(matrix, t, global_gap)
    assert incremental(matrix, t, global_gap) == weights
    assert all(not (a & b and a - b and b - a and taxa - (a | b))
               for a, b in combinations(weights, 2))
    result = reconstructed(n, weights, t)
    assert all(result[x][y] >= 0 for x, y in product(range(n), repeat=2))
    assert four_point(result)
    if t == 0:
        assert (result == matrix) == four_point(matrix)
        assert all(weight == weights[taxa - a] for a, weight in weights.items())
    if t == 1:
        assert ultrametric(result)
        assert (result == matrix) == ultrametric(matrix)
        for size in range(1, n):
            for side in combinations(range(n), size):
                if global_gap:
                    strict_ball = gap(matrix, side, taxa - set(side)) > 0
                else:
                    strict_ball = all(matrix[a][b] < matrix[a][c]
                                      for a, b, c in product(side, side, taxa - set(side)))
                assert (frozenset(side) in weights) == strict_ball


def from_entries(n, entries):
    rows = [[0] * n for _ in range(n)]
    for (a, b), value in zip(combinations(range(n), 2), entries, strict=True):
        rows[a][b] = rows[b][a] = value
    return tuple(tuple(row) for row in rows)


def main():
    samples = 0
    for n in range(1, 5):
        for entries in product(range(3), repeat=n * (n - 1) // 2):
            matrix = from_entries(n, entries)
            for t in (F(0), F(1, 4), F(1, 2), F(3, 4), F(1)):
                for global_gap in (False, True):
                    check_case(matrix, t, global_gap)
                    samples += 1
    rng = Random(1971)
    for n in range(5, 9):
        for _ in range(8):
            matrix = from_entries(n, [rng.randrange(16) for _ in range(n * (n - 1) // 2)])
            for global_gap in (False, True):
                check_case(matrix, F(1, 3), global_gap)
                samples += 1
    star = from_entries(4, (2, 4, 4, 4, 4, 6))
    three = from_entries(3, (1, 1, 1))
    for t in map(F, ("0", "1/4", "1/2", "3/4", "1")):
        assert score(star, {0, 1}, {2, 3}, t) == 2*t
        assert score(star, {2, 3}, {0, 1}, t) == -2*t
        assert score(three, {0, 1}, {2}, t) == (1-t)/2
    different_balls = from_entries(4, (4, 3, 5, 3, 5, F(7, 2)))
    side = frozenset({0, 1, 2})
    assert side in exhaustive(different_balls, F(1))
    assert side not in exhaustive(different_balls, F(1), global_gap=True)
    print(f"Passed {samples} exact reconstruction and incremental scoring cases.")


if __name__ == "__main__":
    main()
