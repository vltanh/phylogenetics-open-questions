#!/usr/bin/env python3
"""Enumerate small alignments and compare both prefix algorithms."""

from functools import cache
from itertools import product
from math import inf


def unit(a, b):
    return int(a != b)


@cache
def alignments(x, y):
    if not x and not y:
        return ((),)
    paths = []
    if x:
        paths.extend(((x[0], None),) + tail for tail in alignments(x[1:], y))
    if y:
        paths.extend(((None, y[0]),) + tail for tail in alignments(x, y[1:]))
    if x and y:
        paths.extend(((x[0], y[0]),) + tail for tail in alignments(x[1:], y[1:]))
    return tuple(paths)


def alignment_cost(columns, price, spacing):
    cost, run = 0, 0
    for a, b in columns:
        if a == b:
            run += 1
        else:
            cost += price(a, b) + spacing(run)
            run = 0
    return cost


def edit_edges(x, y, i, j, price):
    if i:
        yield i - 1, j, price(x[i - 1], None)
    if j:
        yield i, j - 1, price(None, y[j - 1])
    if i and j and x[i - 1] != y[j - 1]:
        yield i - 1, j - 1, price(x[i - 1], y[j - 1])


def prefix_distance(x, y, price, spacing):
    m, n = len(x), len(y)
    matches = [[0] * (n + 1) for _ in range(m + 1)]
    ending = [[inf] * (n + 1) for _ in range(m + 1)]
    ending[0][0] = 0
    for i in range(m + 1):
        for j in range(n + 1):
            if i == j == 0:
                continue
            if i and j and x[i - 1] == y[j - 1]:
                matches[i][j] = 1 + matches[i - 1][j - 1]
            ending[i][j] = min(
                edge + ending[p - r][q - r] + spacing(r)
                for p, q, edge in edit_edges(x, y, i, j, price)
                for r in range(matches[p][q] + 1)
            )
    return min(ending[m - r][n - r] for r in range(matches[m][n] + 1))


def affine_distance(x, y, price, intercept, slope):
    m, n = len(x), len(y)
    charged = [[0] * (n + 1) for _ in range(m + 1)]
    free = [[0] * (n + 1) for _ in range(m + 1)]
    for i in range(m + 1):
        for j in range(n + 1):
            if i == j == 0:
                continue
            ending = min(
                edge + intercept + charged[p][q]
                for p, q, edge in edit_edges(x, y, i, j, price)
            )
            charged[i][j] = free[i][j] = ending
            if i and j and x[i - 1] == y[j - 1]:
                charged[i][j] = min(ending, charged[i - 1][j - 1] + slope)
                free[i][j] = min(ending, free[i - 1][j - 1])
    return free[m][n]


def main():
    words = [
        ''.join(letters) for length in range(5)
        for letters in product("AB", repeat=length)
    ]
    coordinates = {None: 0, "A": 1, "B": 3}
    varied = lambda a, b: abs(coordinates[a] - coordinates[b])
    for price, spacing, affine in (
        (unit, lambda r: r**3, None),
        (unit, lambda r: 2 + r, (2, 1)),
        (unit, lambda r: 1 + 4 * r, (1, 4)),
        (varied, lambda r: 2 + r, (2, 1)),
    ):
        distances = {}
        for x, y in product(words, repeat=2):
            expected = min(alignment_cost(a, price, spacing) for a in alignments(x, y))
            assert prefix_distance(x, y, price, spacing) == expected, (x, y)
            if affine is not None:
                assert affine_distance(x, y, price, *affine) == expected, (x, y)
            distances[x, y] = expected
        for x, y in product(words, repeat=2):
            assert distances[x, y] == distances[y, x], (x, y)
            assert (distances[x, y] == 0) == (x == y), (x, y)
        for x, y, z in product(words, repeat=3):
            assert distances[x, z] <= distances[x, y] + distances[y, z], (x, y, z)

    spacing = lambda r: 2 + r
    assert prefix_distance("AA", "BA", unit, spacing) == 3
    assert prefix_distance("AA", "AB", unit, spacing) == 4
    nonmonotone = lambda r: 2 if r == 0 else 0
    for x, y, expected in (("", "AA", 6), ("", "A", 3), ("A", "AA", 1)):
        assert prefix_distance(x, y, unit, nonmonotone) == expected
    print(f"Checked {4 * len(words)**2} pair scores and {4 * len(words)**3} triangles.")


if __name__ == "__main__":
    main()
