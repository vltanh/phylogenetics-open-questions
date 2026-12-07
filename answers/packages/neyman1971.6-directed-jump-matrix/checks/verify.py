"""Check the directed kernel and triplet cells with exact rational arithmetic."""

from fractions import Fraction as F
from itertools import product
from math import factorial


def series(matrix, x, cutoff):
    """Return the matrix Taylor polynomial and its scalar coefficient sum."""
    n = len(matrix)
    powers = [[F(i == j) for j in range(n)] for i in range(n)]
    total = [row.copy() for row in powers]
    normalizer = F(1)
    for k in range(1, cutoff + 1):
        powers = [
            [sum(powers[i][l] * matrix[l][j] for l in range(n)) for j in range(n)]
            for i in range(n)
        ]
        coefficient = x ** k / factorial(k)
        total = [
            [total[i][j] + coefficient * powers[i][j] for j in range(n)]
            for i in range(n)
        ]
        normalizer += coefficient
    return total, normalizer


def tail_bound(x, cutoff):
    """Bound the scalar exponential tail by a geometric series."""
    ratio = x / (cutoff + 2)
    assert 0 <= ratio < 1
    return x ** (cutoff + 1) / factorial(cutoff + 1) / (1 - ratio)


def checked_kernel(destinations, x, cutoff=24):
    n = len(destinations)
    assert all(destinations[i][i] == 0 and sum(row) == 1 and min(row) >= 0
               for i, row in enumerate(destinations))
    numerator, normalizer = series(destinations, x, cutoff)
    probabilities = [[a / normalizer for a in row] for row in numerator]
    generator = [[v - (i == j) for j, v in enumerate(row)]
                 for i, row in enumerate(destinations)]
    direct, _ = series(generator, x, cutoff)
    # The generator has row absolute norm 2 and every jump power is stochastic.
    error = tail_bound(2 * x, cutoff) + tail_bound(x, cutoff)
    assert all(abs(probabilities[i][j] - direct[i][j]) <= error
               for i, j in product(range(n), repeat=2))
    assert all(sum(row) == 1 and min(row) >= 0 for row in probabilities)
    return probabilities


def labelled_cells(root, out, stem, sister):
    cells = [F(0)] * 5
    n = len(root)
    for a, b, c in product(range(n), repeat=3):
        label = (4 if a == b == c else 1 if b == c else 2 if a == c
                 else 3 if a == b else 0)
        cells[label] += sum(
            root[i] * out[i][a] * stem[i][j] * sister[j][b] * sister[j][c]
            for i, j in product(range(n), repeat=2)
        )
    return tuple(cells)


def pair_event_cells(root, out, stem, sister):
    all_equal = F(0)
    sisters_equal = F(0)
    outgroup_matches_sister = F(0)
    for i, j in product(range(len(root)), repeat=2):
        mass = root[i] * stem[i][j]
        sisters_equal += mass * sum(b * b for b in sister[j])
        for a, b in zip(out[i], sister[j], strict=True):
            outgroup_matches_sister += mass * a * b
            all_equal += mass * a * b * b
    first = sisters_equal - all_equal
    second = outgroup_matches_sister - all_equal
    distinct = 1 - all_equal - first - 2 * second
    return distinct, first, second, second, all_equal


def check_cells(destinations, root, horizon, sister_time):
    matrices = [checked_kernel(destinations, x) for x in
                (horizon, horizon - sister_time, sister_time)]
    obtained = labelled_cells(root, *matrices)
    assert obtained == pair_event_cells(root, *matrices)
    assert min(obtained) >= 0 and sum(obtained) == 1
    assert obtained[2] == obtained[3]
    return obtained


def main():
    binary = ((0, 1), (1, 0))
    assert check_cells(binary, (F(1, 3), F(2, 3)), F(3, 2), F(1, 2))[0] == 0
    assert check_cells(binary, (1, 0), F(0), F(0)) == (0, 0, 0, 0, 1)

    directed = ((0, 1, 0), (1, 0, 0), (1, 0, 0))
    assert check_cells(directed, (1, 0, 0), F(3, 2), F(1, 2))[0] == 0
    assert check_cells(directed, (0, 0, 1), F(3, 2), F(1, 2))[0] > 0
    assert check_cells(directed, (F(1, 3), F(1, 3), F(1, 3)), F(3, 2), F(0))[:1] == (0,)

    for n in (2, 3, 4):
        symmetric = [[F(0) if i == j else F(1, n - 1) for j in range(n)] for i in range(n)]
        x = F(2, 3)
        kernel = checked_kernel(symmetric, x)
        y = x * n / (n - 1)
        _, norm = series([[F(1)]], y, 24)
        decay = 1 / norm
        error = tail_bound(y, 24) + tail_bound(x, 24)
        assert all(abs(kernel[i][j] - ((1 - decay) / n + (decay if i == j else 0))) <= error
                   for i, j in product(range(n), repeat=2))
    print("Verified the directed kernel, source's symmetric specialization, and equality cells")


if __name__ == "__main__":
    main()
