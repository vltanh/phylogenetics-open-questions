#!/usr/bin/env python3
"""Exact rational algorithms accompanying the Stiefel containment theorem.

No third-party dependencies.  max_assignment uses the classical Hungarian
shortest-augmenting-path algorithm, with the sign changed for maximization.
The algorithm implementation is independently checked; it is not extracted
from the Lean draft and its running-time claim is a mathematical analysis.
"""

from fractions import Fraction
from itertools import combinations


def max_assignment(matrix, columns):
    """Tropical determinant of a square column submatrix, in O(r^3) operations."""
    r = len(matrix)
    if len(columns) != r:
        raise ValueError("A maximal minor needs exactly r distinct columns")
    if len(set(columns)) != r:
        raise ValueError("Columns must be distinct")
    # Index 0 is the auxiliary column of the standard Hungarian algorithm.
    u, v = [Fraction(0)] * (r + 1), [Fraction(0)] * (r + 1)
    p, way = [0] * (r + 1), [0] * (r + 1)
    for i in range(1, r + 1):
        p[0], j0 = i, 0
        minv, used = [None] * (r + 1), [False] * (r + 1)
        while True:
            used[j0] = True
            i0, delta, j1 = p[j0], None, 0
            for j in range(1, r + 1):
                if used[j]:
                    continue
                cur = -Fraction(matrix[i0 - 1][columns[j - 1]]) - u[i0] - v[j]
                if minv[j] is None or cur < minv[j]:
                    minv[j], way[j] = cur, j0
                if delta is None or minv[j] < delta:
                    delta, j1 = minv[j], j
            if delta is None:
                raise AssertionError("Finite complete assignment must augment")
            for j in range(r + 1):
                if used[j]:
                    u[p[j]] += delta
                    v[j] -= delta
                elif minv[j] is not None:
                    minv[j] -= delta
            j0 = j1
            if p[j0] == 0:
                break
        while True:
            j1 = way[j0]
            p[j0] = p[j1]
            j0 = j1
            if j0 == 0:
                break
    return sum(Fraction(matrix[p[j] - 1][columns[j - 1]]) for j in range(1, r + 1))


def two_max(values):
    values = list(values)
    top = max(values)
    return sum(v == top for v in values) >= 2


def taxon_edges(n):
    return list(combinations(range(n), 2))


def taxon_triangles(n):
    edges = {edge: i for i, edge in enumerate(taxon_edges(n))}
    for i, j, k in combinations(range(n), 3):
        yield (edges[i, j], edges[i, k], edges[j, k])


def is_ultrametric(row, n):
    if len(row) != n * (n - 1) // 2:
        return False
    return all(two_max(row[i] for i in triple) for triple in taxon_triangles(n))


def low_coordinate(row, triple):
    values = [row[i] for i in triple]
    if values[0] == values[1] == values[2]:
        return None
    low = min(values)
    if values.count(low) != 1 or not two_max(values):
        raise ValueError("The input row is not ultrametric on this triple")
    return triple[values.index(low)]


def classify_two_ultrametrics(u, v, n):
    """O(n^3) containment decision, with a positive violating point on failure."""
    if not is_ultrametric(u, n) or not is_ultrametric(v, n):
        raise ValueError("Both input rows must be ultrametrics")
    u, v = list(map(Fraction, u)), list(map(Fraction, v))
    for triple in taxon_triangles(n):
        low_u, low_v = low_coordinate(u, triple), low_coordinate(v, triple)
        if low_u is None or low_u != low_v:
            continue
        # A shared low coordinate makes its two minors smaller than the
        # minor joining the high coordinates.  Lower one high coordinate.
        pivot = next(i for i in triple if i != low_u)
        bound = 2 * max(abs(a) for row in (u, v) for a in row)
        shift = 3 * bound + 2
        x = [Fraction(1) if j == pivot else max(u[pivot] + v[j], u[j] + v[pivot]) + shift
             for j in range(len(u))]
        return {"contained": False, "triangle": triple, "shared_low": low_u,
                "pivot": pivot, "point": x, "minor_bound": bound}
    return {"contained": True, "point": None}


def higher_rank_witness(matrix, triangle):
    """O(e r^3) exact arithmetic construction; every coordinate is positive.

    The rows need not be ultrametric.  The result lies in their rank-r
    Stiefel space and violates the given three-coordinate ultrametric
    constraint.  Matrix entries must be finite rational numbers, r>=3,
    and r<=e.  This computes at most e-r+1 assignment problems rather
    than enumerating every maximal minor.
    """
    matrix = [list(map(Fraction, row)) for row in matrix]
    r = len(matrix)
    if not matrix:
        raise ValueError("Empty matrix")
    e = len(matrix[0])
    if any(len(row) != e for row in matrix) or not 3 <= r <= e:
        raise ValueError("Need a rectangular finite matrix with 3 <= r <= e")
    a, b, c = triangle
    if len(set(triangle)) != 3 or not all(0 <= i < e for i in triangle):
        raise ValueError("Need three distinct valid coordinates")
    support = [a, b]
    for i in range(e):
        if len(support) == r - 1:
            break
        if i not in support and i != c:
            support.append(i)
    support = tuple(sorted(support))
    if len(support) != r - 1 or c in support:
        raise AssertionError("Obstruction support construction failed")
    C = max(abs(value) for row in matrix for value in row)
    B = r * C
    shift = 3 * B + 2
    x = [Fraction(1) if j in support else max_assignment(matrix, (*support, j)) + shift
         for j in range(e)]
    return {"point": x, "support": support, "triangle": triangle, "minor_bound": B}


def all_minors(matrix):
    """Exponential reference routine used only by the small independent checks."""
    return {frozenset(cols): max_assignment(matrix, cols)
            for cols in combinations(range(len(matrix[0])), len(matrix))}


def satisfies_circuits(point, minors, r):
    return all(two_max(minors[frozenset(J) - {i}] + point[i] for i in J)
               for J in combinations(range(len(point)), r + 1))


def line_minor_table(u, v):
    return {frozenset((i, j)): max(u[i] + v[j], u[j] + v[i])
            for i, j in combinations(range(len(u)), 2)}


if __name__ == "__main__":
    # Same cherry, hence a common resolved triplet: containment fails.
    result = classify_two_ultrametrics([0, 1, 1], [-1, 1, 1], 3)
    print({k: [str(x) for x in v] if k == "point" and v else v for k, v in result.items()})
    # Different cherries: containment holds for the whole tropical line.
    print(classify_two_ultrametrics([0, 1, 1], [1, 0, 1], 3))
