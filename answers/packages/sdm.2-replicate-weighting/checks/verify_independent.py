"""Exact regressions for independent-repeat expectation and affine fitting."""

from fractions import Fraction
from itertools import permutations, product
from math import prod

from replicate import cross_hessian, fit


def primitive_cross(left, metric, right, i, j):
    return sum(left[a][i] * metric[a][b] * right[b][j]
               for a in range(len(metric)) for b in range(len(metric)))


def enumerate_cross(panels, metric):
    n = len(panels[0][0])
    pairs = [(left, right) for a, left in enumerate(panels)
             for b, right in enumerate(panels) if a != b]
    return [[sum(primitive_cross(left, metric, right, i, j) for left, right in pairs) /
             Fraction(len(pairs)) for j in range(n)] for i in range(n)]


def determinant(matrix):
    n = len(matrix)
    return sum((-1) ** sum(p[i] > p[j] for i in range(n) for j in range(i + 1, n))
               * prod(matrix[i][p[i]] for i in range(n))
               for p in permutations(range(n)))


def affine_minimizer(hessian):
    n = len(hessian)
    kkt = [list(row) + [1] for row in hessian] + [[1] * n + [0]]
    denominator = determinant(kkt)
    assert denominator
    columns = []
    for column in range(n):
        replaced = [row[:column] + [n if i == n else 0] + row[column + 1:]
                    for i, row in enumerate(kkt)]
        columns.append(determinant(replaced) / denominator)
    return tuple(columns)


def check_panel_laws():
    mean = [[6, -3, 0], [0, 3, -2]]
    metric = [[5, 2], [2, 3]]
    directions = (
        [[1, -2, 1], [2, 1, -2]],
        [[1, 0, 2], [1, 3, 1]],
        [[-1, 1, 2], [2, -1, -2]],
    )
    magnitudes = (
        (Fraction(-1, 7), Fraction(1, 7)),
        (Fraction(-1, 17), Fraction(-1, 17), Fraction(2, 17)),
        (Fraction(-1, 19), Fraction(1, 19)),
    )
    laws = [
        [[[x + t * y for x, y in zip(row, direction)] for row, direction in zip(mean, delta)]
         for t in points]
        for delta, points in zip(directions, magnitudes)
    ]
    ensemble = [cross_hessian(iter(panels), metric) for panels in product(*laws)]
    for panels, hessian in zip(product(*laws), ensemble):
        assert hessian == enumerate_cross(panels, metric)
        assert fit(hessian) == affine_minimizer(hessian)
    expected = [[sum(h[i][j] for h in ensemble) / len(ensemble) for j in range(3)]
                for i in range(3)]
    noiseless = [[primitive_cross(mean, metric, mean, i, j) for j in range(3)]
                 for i in range(3)]
    assert expected == noiseless
    assert fit(expected) == (Fraction(1, 2), 1, Fraction(3, 2))
    coupled = [cross_hessian([panel, panel], metric) for panel in laws[0]]
    assert sum(h[0][0] for h in coupled) / len(coupled) > noiseless[0][0]


def check_stream_buffers():
    def stream():
        buffer = [[1, 2]]
        yield buffer
        buffer[0][:] = [2, 5]
        yield buffer

    corrected = cross_hessian(stream(), [[1]])
    assert corrected == [[2, Fraction(9, 2)], [Fraction(9, 2), 10]]
    assert isinstance(corrected[0][1], Fraction)
    for bad in ([[2, 2], [-1, 2]], [[1]], [[1, 2], [2]]):
        try:
            fit(bad)
        except ValueError:
            continue
        raise AssertionError("an invalid Hessian should be rejected")


if __name__ == "__main__":
    check_panel_laws()
    check_stream_buffers()
    print("PASS: independent unequal panel laws, dependent-repeat bias and exact streaming")
