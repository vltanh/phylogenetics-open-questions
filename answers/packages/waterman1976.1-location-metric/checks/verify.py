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


def block_cost(columns, c, spacing, distinct):
    """Read each uninterrupted group of edit columns as a single replacement."""
    i = value = run = 0
    while i < len(columns):
        a, b = columns[i]
        if a == b:
            run += 1
            i += 1
            continue
        left, right = [], []
        while i < len(columns):
            a, b = columns[i]
            if a == b:
                break
            if a is not None:
                left.append(a)
            if b is not None:
                right.append(b)
            i += 1
        if distinct and left == right:
            return inf
        value += spacing(run) + c * (len(left) + len(right))
        run = 0
    return value


def block_dp(x, y, c, a, b):
    """Affine block cost from match suffixes, including the first opening."""
    m, n = len(x), len(y)
    table = lambda: [[inf] * (n + 1) for _ in range(m + 1)]
    charged, free, next_fee = table(), table(), table()
    charged[0][0] = free[0][0] = 0
    next_fee[0][0] = a

    def price(u, v):
        return c * (int(u is not None) + int(v is not None))

    for i in range(m + 1):
        for j in range(n + 1):
            if i == j == 0:
                continue
            end = min(
                next_fee[p][q] + w for p, q, w in edit_edges(x, y, i, j, price)
            )
            charged[i][j] = free[i][j] = next_fee[i][j] = end
            if i and j and x[i - 1] == y[j - 1]:
                extension = b + charged[i - 1][j - 1]
                charged[i][j] = min(end, extension)
                free[i][j] = min(end, free[i - 1][j - 1])
                next_fee[i][j] = min(end, a + extension)
    return free[m][n]


def maximal_defect(words, direct):
    return max(
        direct[x, z] - direct[x, y] - direct[y, z]
        for x, y, z in product(words, repeat=3)
    )


def symmetric(words, direct):
    return {(x, y): max(direct[x, y], direct[y, x]) for x, y in product(words, repeat=2)}


def close_passes(words, direct):
    d = direct.copy()
    for y in words:
        for x, z in product(words, repeat=2):
            d[x, z] = min(d[x, z], d[x, y] + d[y, z])
    return d


def check_blocks(words):
    for c, a, b in ((1, 2, 1), (1, 0, 2), (1, 1, 6)):
        def spacing(r):
            return a + b * r

        d = {}
        for x, y in product(words, repeat=2):
            paths = alignments(x, y)
            val = min(block_cost(A, c, spacing, False) for A in paths)
            assert val == block_dp(x, y, c, a, b), (x, y, c, a, b)
            if b <= 2 * c:
                assert val == min(block_cost(A, c, spacing, True) for A in paths)
            d[x, y] = val
        assert symmetric(words, d) == d == close_passes(words, d)
        assert all((d[x, y] == 0) == (x == y) for x, y in d)


def check_calibration(words):
    def asymmetric(a, b):
        return 1 if a is None else 2

    def cost(r):
        return 3 if r == 0 else 0

    direct = {(x, y): prefix_distance(x, y, asymmetric, cost)
              for x, y in product(words, repeat=2)}
    sym = symmetric(words, direct)
    assert sym != direct
    fee = maximal_defect(words, sym)
    assert fee > 0
    for trial in (fee - 1, fee, fee + 1):
        billed = {(x, y): val + (trial if x != y else 0)
                  for (x, y), val in direct.items()}
        metric = symmetric(words, billed)
        assert (maximal_defect(words, metric) == 0) == (trial >= fee)
        assert all(metric[x, y] == sym[x, y] + trial * (x != y) for x, y in metric)
    closure = close_passes(words, direct)
    assert all(closure[key] <= direct[key] for key in closure)
    assert close_passes(words, closure) == closure
    assert maximal_defect(words, symmetric(words, closure)) == 0
    assert symmetric(words, closure) != sym

    decreasing = lambda r: 2 if r == 0 else 0
    for n in range(1, 9):
        x, y, z = "", "A" * n, "A" * (2 * n)
        assert [prefix_distance(u, v, unit, decreasing)
                for u, v in ((x, z), (x, y), (y, z))] == [6 * n, 3 * n, n]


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
    check_blocks(words)
    check_calibration(words)
    print("Enumeration, prefix algorithms, block costs and metric calibration agree.")


if __name__ == "__main__":
    main()
