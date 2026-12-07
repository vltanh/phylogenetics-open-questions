"""Exact Yule moments, corrected tolls and the equal-height rank witness."""

from fractions import Fraction as Q
from functools import cache
from itertools import product


ZERO = (Q(0),) * 5


def add(*vectors):
    return tuple(sum(entries) for entries in zip(*vectors, strict=True))


def sub(left, right):
    return tuple(a - b for a, b in zip(left, right, strict=True))


def size_tolls(i, j):
    n = i + j
    if n < 4:
        return Q(0), Q(0), Q(0), Q(0)
    least = (n + 1) // 2
    ordinary = Q(max(i, j) - least, n - 1 - least)
    factor = Q(n - 1, n) if n % 2 == 0 else Q(1)
    return ordinary, factor * ordinary, Q(1), factor * (1 + (i == j))


@cache
def summary(tree):
    if tree is None:
        return 1, 0, ZERO, Q(1)
    left, right = tree
    i, h, a, p = summary(left)
    j, k, b, q = summary(right)
    height = 1 + max(h, k)
    toll = (Q(1, height),) + size_tolls(i, j)
    return i + j, height, add(a, b, toll), p * q / (i + j - 1)


@cache
def ordered_trees(n):
    if n == 1:
        return (None,)
    return tuple((left, right) for k in range(1, n)
                 for left, right in product(ordered_trees(k), ordered_trees(n - k)))


def determinant(matrix):
    rows = [list(row) for row in matrix]
    value = Q(1)
    for i in range(len(rows)):
        j = next(j for j in range(i, len(rows)) if rows[j][i])
        if j != i:
            rows[i], rows[j] = rows[j], rows[i]
            value = -value
        pivot = rows[i][i]
        value *= pivot
        for j in range(i + 1, len(rows)):
            factor = rows[j][i] / pivot
            rows[j] = [a - factor * b for a, b in zip(rows[j], rows[i], strict=True)]
    return value


def witness():
    o = None
    d = (o, o)
    e = (d, o)
    a = (d, d)
    h = (a, d)
    j = (a, o)
    ell = (e, o)
    trees = (((h, o), o), ((j, d), o), ((j, o), d), (((e, e), o), o),
             (((e, d), d), o), ((ell, e), o))
    scores = []
    for tree in trees:
        n, height, values, prob = summary(tree)
        assert (n, height) == (8, 5) and prob > 0
        scores.append(values)
    assert scores == [
        (Q(257, 60), Q(5, 2), Q(55, 24), Q(4), Q(101, 24)),
        (Q(257, 60), Q(5, 2), Q(19, 8), Q(4), Q(35, 8)),
        (Q(257, 60), Q(8, 3), Q(29, 12), Q(4), Q(101, 24)),
        (Q(227, 60), Q(2), Q(15, 8), Q(3), Q(85, 24)),
        (Q(257, 60), Q(3, 2), Q(11, 8), Q(3), Q(23, 8)),
        (Q(227, 60), Q(2), Q(13, 8), Q(3), Q(21, 8)),
    ]
    assert determinant([sub(row, scores[0]) for row in scores[1:]]) == Q(5, 1728)


def finite_recurrences():
    means, toll_means, innovations = {}, {}, {}
    records = 0
    for n in range(1, 10):
        trees = ordered_trees(n)
        mass = tuple(summary(tree)[3] for tree in trees)
        assert sum(mass) == 1
        first = tuple(summary(tree)[2] for tree in trees)
        means[n] = tuple(sum(p * value for p, value in zip(mass, c, strict=True))
                         for c in zip(*first, strict=True))
        tolls = []
        parents = []
        for tree, row in zip(trees, first, strict=True):
            if tree is None:
                tolls.append(ZERO)
                parents.append(ZERO)
            else:
                i, _, a, _ = summary(tree[0])
                j, _, b, _ = summary(tree[1])
                tolls.append(sub(row, add(a, b)))
                parents.append(add(sub(a, means[i]), sub(b, means[j])))
        toll_means[n] = tuple(sum(p * value for p, value in zip(mass, c, strict=True))
                              for c in zip(*tolls, strict=True))
        centered = [sub(row, means[n]) for row in first]
        residual = [sub(row, children) for row, children in zip(centered, parents, strict=True)]
        for a in range(5):
            expected = toll_means[n][a] + 2 * n * sum(
                toll_means[k][a] / (k * (k + 1)) for k in range(1, n))
            assert means[n][a] == expected
            for b in range(a, 5):
                cov = sum(p * row[a] * row[b] for p, row in zip(mass, centered, strict=True))
                term = sum(p * (t[a] * t[b] + u[a] * t[b] + t[a] * u[b])
                           for p, t, u in zip(mass, residual, parents, strict=True))
                assert cov == term + 2 * n * sum(innovations[k, a, b] / (k * (k + 1))
                                                 for k in range(1, n))
                innovations[n, a, b] = term
        records += len(trees)
    return records


def bounds():
    for n in range(4, 201):
        tolls = [size_tolls(i, n - i) for i in range(1, n)]
        means = tuple(sum(column) / (n - 1) for column in zip(*tolls, strict=True))
        expected = Q(n, 2 * (n - 1)) if n % 2 == 0 else Q(1, 2)
        assert means == (expected, Q(1, 2), Q(1), Q(1))


if __name__ == "__main__":
    witness()
    bounds()
    print(f"Checked all moment recurrences on {finite_recurrences()} ordered shapes, "
          "197 size-toll identities, and the rank-five replacement witness.")
