"""Recover site partitions from a complete matrix of exact Hamming counts."""

from collections import defaultdict
from fractions import Fraction
from itertools import product
from math import lcm


def row_basis(matrix):
    """Indices of independent rows, using exact elimination."""
    echelon = {}
    indices = []
    for index, row in enumerate(matrix):
        values = list(map(Fraction, row))
        for col, pivot in sorted(echelon.items()):
            factor = values[col]
            if factor:
                values = [a - factor * b for a, b in zip(values, pivot, strict=True)]
        col = next((i for i, value in enumerate(values) if value), None)
        if col is not None:
            factor = values[col]
            echelon[col] = [value / factor for value in values]
            indices.append(index)
    return indices


def rref(matrix):
    """Reduced echelon form and pivot columns."""
    rows = [list(map(Fraction, row)) for row in matrix]
    pivots = []
    for col in range(len(rows[0])):
        start = len(pivots)
        i = next((i for i in range(start, len(rows)) if rows[i][col]), None)
        if i is None:
            continue
        rows[start], rows[i] = rows[i], rows[start]
        divisor = rows[start][col]
        rows[start] = [value / divisor for value in rows[start]]
        for i, row in enumerate(rows):
            if i != start and row[col]:
                rows[i] = [a - row[col] * b for a, b in zip(row, rows[start], strict=True)]
        pivots.append(col)
        if len(pivots) == len(rows):
            break
    return rows, pivots


def dot(row, column):
    return sum(a * b for a, b in zip(row, column, strict=True))


def hamming(alignment):
    return [[sum(a != b for a, b in zip(row, other, strict=True)) for other in alignment]
            for row in alignment]


def decode(counts, sites, letters):
    """Return one compatible alignment in the recovered orbit, or raise ValueError."""
    if sites < 1 or letters < 2 or not counts:
        raise ValueError("Expected at least one leaf and site and two states")
    if any(len(row) != len(counts) for row in counts):
        raise ValueError("Hamming matrix must be square")

    # A scalar multiplier changes neither rank nor column span.
    gram = [[sites * (letters - 1) - letters * entry for entry in row]
            for row in counts]
    dimension = sites * (letters - 1)
    basis = row_basis(gram)
    if len(basis) != dimension:
        raise ValueError("Gram matrix lacks the expected full rank")
    augmented = [[gram[i][j] for j in basis] + [int(a == b) for b in range(dimension)]
                 for a, i in enumerate(basis)]
    inverse_rows, pivots = rref(augmented)
    if pivots != list(range(dimension)):
        raise ValueError("Chosen Gram submatrix is singular")
    inverse_columns = tuple(zip(*(row[dimension:] for row in inverse_rows), strict=True))
    transfer = [[dot([row[j] for j in basis], column) for column in inverse_columns]
                for row in gram]
    # Clear denominators once per row. A single offending entry rejects a candidate.
    integers = []
    for row in transfer:
        scale = lcm(*(x.denominator for x in row))
        integers.append((scale, tuple(int(scale * x) for x in row)))
    bounds = (-1, letters - 1)
    candidates = []
    for values in product(bounds, repeat=dimension):
        column = []
        for scale, row in integers:
            entry = dot(row, values)
            if entry == -scale:
                column.append(-1)
            elif entry == scale * (letters - 1):
                column.append(letters - 1)
            else:
                break
        else:
            candidates.append(tuple(column))
    if len(candidates) != sites * letters:
        raise ValueError("Unexpected number of centered indicator columns")

    basis_rows = [[column[i] for column in candidates] for i in basis]
    reduced, pivots = rref(basis_rows)
    free = [j for j in range(len(candidates)) if j not in pivots]
    signatures = [tuple(Fraction(j == a) for a in free) for j in range(len(candidates))]
    for row, pivot in zip(reduced, pivots, strict=True):
        signatures[pivot] = tuple(-row[j] for j in free)
    groups = defaultdict(list)
    for signature, column in zip(signatures, candidates, strict=True):
        groups[signature].append(column)
    if len(groups) != sites or any(len(block) != letters for block in groups.values()):
        raise ValueError("Indicator columns fail to group into sites")

    alignment = [[] for _ in counts]
    for block in groups.values():
        for row, entries in zip(alignment, zip(*block, strict=True), strict=True):
            if entries.count(letters - 1) != 1:
                raise ValueError("Indicator columns fail to partition the taxa")
            row.append(entries.index(letters - 1))
    if hamming(alignment) != [list(row) for row in counts]:
        raise ValueError("Recovered alignment fails to realize the counts")
    return alignment
