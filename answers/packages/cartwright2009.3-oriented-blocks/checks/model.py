"""Exact forward likelihood for an oriented block model on two unaligned strings."""
from dataclasses import dataclass
from fractions import Fraction
from itertools import product


@dataclass(frozen=True)
class Model:
    continuation: Fraction
    survival: tuple[Fraction, Fraction]
    insertion: tuple[Fraction, Fraction]
    deletion_mass: tuple[Fraction, ...]
    insertion_mass: tuple[Fraction, ...]
    letter: dict[str, Fraction]
    shared_letter: dict[tuple[str, str], Fraction]

    def deletion_length(self, length):
        return self.deletion_mass[length - 1] if 1 <= length <= len(self.deletion_mass) else 0

    def insertion_length(self, length):
        return self.insertion_mass[length - 1] if 1 <= length <= len(self.insertion_mass) else 0


def table(rows, columns):
    return [[0] * columns for _ in range(rows)]


def forward(first, second, model, marks=(1, 1, 1, 1)):
    """Sum paths with optional marks for the two deletion and two insertion counts."""
    delete_first, delete_second, insert_first, insert_second = marks
    rows, columns = len(first) + 1, len(second) + 1
    complete = table(rows, columns)
    ancestral = table(rows, columns)
    first_insert = table(rows, columns)
    p1, p2 = model.survival
    u1, u2 = model.insertion
    q = model.continuation
    b0 = q * (1 - p1) * (1 - p2) * delete_first * delete_second
    c0, d0 = 1 - u1, 1 - u2
    closure = 1 - b0 * c0 * d0
    if closure <= 0:
        raise ValueError('Silent geometric series diverges')

    for i, j in product(range(rows), range(columns)):
        b_positive = c_positive = d_positive = 0
        letters = 1
        for k in range(1, i + 1):
            letters *= model.letter[first[i - k]]
            b_positive += p1 * (1 - p2) * delete_second * model.deletion_length(k) * letters * complete[i - k][j]
            c_positive += u1 * insert_first * model.insertion_length(k) * letters * ancestral[i - k][j]
        letters = 1
        for k in range(1, j + 1):
            letters *= model.letter[second[j - k]]
            b_positive += (1 - p1) * p2 * delete_first * model.deletion_length(k) * letters * complete[i][j - k]
            d_positive += u2 * insert_second * model.insertion_length(k) * letters * first_insert[i][j - k]
        letters = 1
        for k in range(1, min(i, j) + 1):
            letters *= model.shared_letter[first[i - k], second[j - k]]
            b_positive += p1 * p2 * model.deletion_length(k) * letters * complete[i - k][j - k]
        b_positive *= q
        complete[i][j] = (int(i == j == 0) + d0 * (c0 * b_positive + c_positive) + d_positive) / closure
        ancestral[i][j] = b0 * complete[i][j] + b_positive
        first_insert[i][j] = c0 * ancestral[i][j] + c_positive
    return (1 - q) * complete[-1][-1]
