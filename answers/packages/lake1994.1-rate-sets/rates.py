"""Quartet certificates and exact finite rate-menu fits."""
from fractions import Fraction as Q
from itertools import combinations
from math import log, prod


def certificate(intervals, gamma):
    """Test ab|cd on pairs ordered ab, ac, ad, bc, bd, cd."""
    if not 0 < gamma <= Q(1, 2):
        raise ValueError("invalid conditional frequency floor")
    if any(not 0 <= lo <= hi <= 1 for lo, hi in intervals):
        raise ValueError("invalid mismatch interval")
    ab, ac, ad, bc, bd, cd = intervals
    return gamma * min(max(ac[0], bd[0]), max(ad[0], bc[0])) > 2 * (ab[1] + cd[1])


def vertices(columns, target):
    """Enumerate extreme weights matching rational observation columns."""
    y = (Q(1), *map(Q, target))
    data = [(Q(1), *map(Q, x)) for x in columns]
    if any(len(x) != len(y) for x in data):
        raise ValueError("dimension mismatch")
    for size in range(1, min(len(data), len(y)) + 1):
        for support in combinations(range(len(data)), size):
            rows = [[data[j][i] for j in support] + [value]
                    for i, value in enumerate(y)]
            for k in range(size):
                pivot = next((i for i in range(k, len(rows)) if rows[i][k]), None)
                if pivot is None:
                    break
                rows[pivot], rows[k] = rows[k], rows[pivot]
                rows[k] = [x / rows[k][k] for x in rows[k]]
                for i in range(len(rows)):
                    if i != k and rows[i][k]:
                        rows[i] = [x - rows[i][k]*b for x, b in zip(rows[i], rows[k])]
            else:
                if any(row[-1] for row in rows[size:]):
                    continue
                if any(row[-1] <= 0 for row in rows[:size]):
                    continue
                w = [Q(0)] * len(data)
                for k, j in enumerate(support):
                    w[j] = rows[k][-1]
                yield tuple(w)


def determinant(matrix):
    rows = [list(map(Q, row)) for row in matrix]
    n = len(rows)
    if not n or any(len(row) != n for row in rows):
        raise ValueError("expected a nonempty square matrix")
    value = Q(1)
    for k in range(n):
        pivot = next((i for i in range(k, n) if rows[i][k]), None)
        if pivot is None:
            return Q(0)
        if pivot != k:
            rows[pivot], rows[k] = rows[k], rows[pivot]
            value = -value
        value *= rows[k][k]
        for i in range(k+1, n):
            factor = rows[i][k] / rows[k][k]
            rows[i] = [x - factor*b for x, b in zip(rows[i], rows[k])]
    return value


def similarity(joint):
    """Exact exp(-2d) for a rational joint with positive determinant."""
    mat = [list(map(Q, row)) for row in joint]
    det = determinant(mat)
    left, right = list(map(sum, mat)), list(map(sum, zip(*mat)))
    if det <= 0 or sum(left) != 1 or min(map(min, mat)) < 0:
        raise ValueError("expected probabilities with positive determinant")
    return det**2 / (prod(left) * prod(right))


def distance(weights, similarities):
    """Numerical display of the weighted length from conditional similarities."""
    def length(q):
        if not 0 < q <= 1:
            raise ValueError("expected similarity in (0,1]")
        if q > Q(1, 2):
            from math import log1p
            return -log1p(float(q-1)) / 2
        return (log(q.denominator) - log(q.numerator)) / 2
    return sum(float(w)*length(Q(q)) for w, q in zip(weights, similarities, strict=True))
