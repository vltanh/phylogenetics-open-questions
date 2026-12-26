"""Check the four-state cherry witness with exact rational arithmetic."""

from fractions import Fraction
from itertools import combinations, product

Q = Fraction
STATES = range(4)


def rank(rows):
    matrix = [[Q(x) for x in row] for row in rows]
    pivot = 0
    for column in range(len(matrix[0])):
        candidate = next(
            (i for i in range(pivot, len(matrix)) if matrix[i][column]), None
        )
        if candidate is None:
            continue
        matrix[pivot], matrix[candidate] = matrix[candidate], matrix[pivot]
        for i in range(pivot + 1, len(matrix)):
            ratio = matrix[i][column] / matrix[pivot][column]
            if ratio:
                matrix[i] = [x - ratio * y for x, y in zip(matrix[i], matrix[pivot])]
        pivot += 1
        if pivot == len(matrix):
            break
    return pivot


def translation_matrix(shift):
    return [
        [Q(2 * (a == b) + ((a ^ shift) == b), 3) for b in STATES] for a in STATES
    ]


def outer(a, b):
    return tuple(a[i] * b[j] for i, j in product(STATES, repeat=2))


def at(matrix, i, j):
    return matrix[4 * i + j]


def determinant_gradient(matrix, direction, i, j, k, ell):
    return (
        at(matrix, i, k) * at(direction, j, ell)
        + at(direction, i, k) * at(matrix, j, ell)
        - at(matrix, i, ell) * at(direction, j, k)
        - at(direction, i, ell) * at(matrix, j, k)
    )


def verify_witness():
    identity = [tuple(Q(i == j) for j in STATES) for i in STATES]
    a, b = translation_matrix(1), translation_matrix(2)
    units = [outer(row, row) for row in identity]
    products = [outer(row_a, row_b) for row_a, row_b in zip(a, b)]
    basis = units + products
    assert rank(basis) == 8
    assert all(sum(vector) == 1 for vector in basis)

    covered = set()
    for i, full in enumerate(products):
        rows, columns = {i, i ^ 1}, {i, i ^ 2}
        block = {(j, k) for j, k in product(rows, columns)}
        assert block.isdisjoint(covered)
        covered.update(block)
        assert {(j, k) for j, k in product(STATES, repeat=2) if at(full, j, k)} == block
        assert at(full, i ^ 1, i ^ 2) != 0
    assert len(covered) == 16

    for i in STATES:
        assert rank([a[i], a[i ^ 1]]) == 2
        assert rank([b[i], b[i ^ 2]]) == 2

    minor_indices = list(product(combinations(STATES, 2), repeat=2))
    for vector in basis:
        jacobian = [
            [determinant_gradient(vector, direction, i, j, k, ell) for direction in basis]
            for (i, j), (k, ell) in minor_indices
        ]
        assert rank(jacobian) == 7
    print("Four-state cherry witness: eight independent lines and tangent rank seven at each line.")


if __name__ == "__main__":
    verify_witness()
