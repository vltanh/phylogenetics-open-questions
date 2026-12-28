"""Independent exact checks of observed equations and binary corner elimination."""

from itertools import combinations, product
from random import Random

from sympy import QQ, Matrix, groebner, symbols, zeros


def binary_corner_elimination(orders):
    pairs = list(product(range(2), repeat=2))
    patterns = list(product(range(2), repeat=4))
    variables = dict(zip(patterns, symbols("p0:16")))
    corners = (variables[(0, 0, 0, 0)], variables[(1, 1, 1, 1)])
    observed = tuple(value for value in variables.values() if value not in corners)
    cubic_minors = []

    for order in orders:
        def entry(row, col):
            joined = (*pairs[row], *pairs[col])
            return variables[tuple(joined[i] for i in order)]

        matrix = Matrix(4, 4, entry)
        cubic_minors.extend(
            matrix.extract(rows, cols).det()
            for rows in combinations(range(4), 3)
            for cols in combinations(range(4), 3)
        )

    observed_cubics = [f for f in cubic_minors if f.free_symbols.isdisjoint(corners)]
    ordinary_basis = groebner(cubic_minors, *corners, *observed, domain=QQ)
    elimination = [f for f in ordinary_basis.exprs if f.free_symbols.isdisjoint(corners)]
    assert groebner(elimination, *observed, domain=QQ) == groebner(observed_cubics, *observed, domain=QQ)


def observed_equations(size, sample):
    pairs = list(product(range(size), repeat=2))
    pivot = [pairs.index((i, (i + 1) % size)) for i in range(size)]
    a, b, w, c, d = sample
    full = Matrix(
        size ** 2,
        size ** 2,
        lambda r, s: sum(
            a[pairs[r][0], i] * b[pairs[r][1], i] * w[i, j]
            * c[pairs[s][0], j] * d[pairs[s][1], j]
            for i, j in pairs
        ),
    )
    for state in range(size):
        index = pairs.index((state, state))
        full[index, index] += state + 1
    pivot_matrix = full.extract(pivot, pivot)
    left = full.extract(range(size ** 2), pivot)
    right = full.extract(pivot, range(size ** 2))
    scaled_det = pivot_matrix.det()
    completed = left * pivot_matrix.adjugate() * right
    for row, col in product(range(size ** 2), repeat=2):
        if row == col and pairs[row][0] == pairs[row][1]:
            continue
        assert scaled_det * full[row, col] == completed[row, col]
    for frame in (left, right.T):
        slices = [Matrix(size, size, list(frame[:, j])) for j in range(size)]
        pivot_adjugate = slices[0].adjugate()
        for current in slices[2:]:
            assert slices[1] * pivot_adjugate * current == current * pivot_adjugate * slices[1]


def main():
    binary_corner_elimination(((0, 1, 2, 3),))
    binary_corner_elimination(((0, 1, 2, 3), (0, 2, 1, 3), (0, 2, 3, 1)))
    rng = Random(1315)
    for size in (2, 3, 4):
        for trial in range(5):
            sample = [Matrix(size, size, [rng.randrange(-2, 3) for _ in range(size ** 2)])
                      for _ in range(5)]
            if trial == 0:
                sample[0][0, :] = zeros(1, size)
            if trial == 1:
                sample[2] = zeros(size)
            observed_equations(size, sample)
    print("Binary resolved and star elimination, model rank equations and both cherry families agree.")


if __name__ == "__main__":
    main()
