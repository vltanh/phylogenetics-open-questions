"""Exact checks of the exhibited chart and the rank-only counterexamples."""

from fractions import Fraction
from itertools import product
from math import prod


def mul(left, right):
    return [[sum(a*b for a, b in zip(row, col)) for col in zip(*right)] for row in left]


def transpose(matrix):
    return list(map(list, zip(*matrix)))


def determinant_and_inverse(matrix):
    size = len(matrix)
    rows = [[Fraction(x) for x in row] + [Fraction(i == j) for j in range(size)]
            for i, row in enumerate(matrix)]
    determinant = Fraction(1)
    for i in range(size):
        pivot = next((j for j in range(i, size) if rows[j][i]), None)
        if pivot is None:
            return 0, None
        if pivot != i:
            rows[pivot], rows[i] = rows[i], rows[pivot]
            determinant = -determinant
        value = rows[i][i]
        determinant *= value
        rows[i] = [item/value for item in rows[i]]
        for j in range(size):
            if j != i:
                factor = rows[j][i]
                rows[j] = [x-factor*y for x, y in zip(rows[j], rows[i])]
    return determinant, [row[size:] for row in rows]


def diagonal(values):
    return [[value if i == j else 0 for j in range(len(values))]
            for i, value in enumerate(values)]


def subtract(left, right):
    return [[a-b for a, b in zip(l, r)] for l, r in zip(left, right)]


def commutator(first, second):
    return subtract(mul(first, second), mul(second, first))


def example(k, perturb=False):
    patterns = list(product(range(k), repeat=2))
    chosen = [(a, (a+1) % k) for a in range(k)]
    positions = [patterns.index(pair) for pair in chosen]
    permutation = [[int((a,b) in chosen) for b in range(k)] for a in range(k)]
    left_slices = [mul(diagonal([(a+1)**j for a in range(k)]), permutation) for j in range(k)]
    if perturb:
        left_slices[2][0][2 % k] += 1
    completed = [[left_slices[chosen.index(c)][a][b] if c in chosen else 0
                  for c in patterns] for a, b in patterns]
    assert all(completed[patterns.index((i,i))][patterns.index((i,i))] == 0 for i in range(k))
    return completed, positions, permutation


def verify(k):
    _, positions, permutation = example(k)
    for perturb in [False, True] if k >= 3 else [False]:
        full, _, _ = example(k, perturb)
        pivot = [[full[i][j] for j in positions] for i in positions]
        det, inverse = determinant_and_inverse(pivot)
        assert det == prod(j-i for i in range(1, k+1) for j in range(i+1, k+1))
        left = [[row[j] for j in positions] for row in full]
        right = [full[i] for i in positions]
        assert mul(mul(left, inverse), right) == full

        def slices(frame):
            return [[column[i:i+k] for i in range(0, k*k, k)] for column in transpose(frame)]

        for frame, spectrum in [(left, list(range(1,k+1))), (transpose(right), [2**i for i in range(k)])]:
            matrices = slices(frame)
            det_base, inv_base = determinant_and_inverse(matrices[0])
            assert det_base and matrices[0] == permutation
            relative = [mul(matrix, inv_base) for matrix in matrices]
            assert relative[1] == diagonal(spectrum) and len(set(spectrum)) == k
            for j, matrix in enumerate(relative[2:], 2):
                comm = commutator(relative[1], matrix)
                if perturb and frame is left and j == 2:
                    entry = [[-int((i,b) == (0,1)) for b in range(k)] for i in range(k)]
                    assert comm == entry
                else:
                    assert comm == [[0]*k for _ in range(k)]
    print(f"k={k}: exact Vandermonde pivot, two simple spectra and rank tests passed" +
          ("; the perturbed slice fails the cherry equation" if k >= 3 else ""))


if __name__ == "__main__":
    for state_count in range(2, 9):
        verify(state_count)
