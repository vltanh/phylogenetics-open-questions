"""Exact reconstruction of short alignments from complete empirical pairwise tables."""

from collections import Counter
from fractions import Fraction
from itertools import product


def row_basis(matrix):
    echelon = {}
    indices = []
    for index, row in enumerate(matrix):
        values = list(map(Fraction, row))
        for col, pivot in sorted(echelon.items()):
            factor = values[col]
            if factor:
                values = [a - factor * b for a, b in zip(values, pivot, strict=True)]
        col = next((i for i, x in enumerate(values) if x), None)
        if col is not None:
            factor = values[col]
            echelon[col] = [value / factor for value in values]
            indices.append(index)
    return indices


def invert(matrix):
    size = len(matrix)
    augmented = [list(map(Fraction, row)) + [Fraction(i == j) for j in range(size)]
                 for i, row in enumerate(matrix)]
    for i in range(size):
        j = next(j for j in range(i, size) if augmented[j][i])
        augmented[i], augmented[j] = augmented[j], augmented[i]
        divisor = augmented[i][i]
        augmented[i] = [x / divisor for x in augmented[i]]
        for j, row in enumerate(augmented):
            if j != i and row[i]:
                factor = row[i]
                augmented[j] = [a - factor * b
                                for a, b in zip(row, augmented[i], strict=True)]
    return [row[size:] for row in augmented]


def vector_product(row, column):
    return sum(a * b for a, b in zip(row, column, strict=True))


def matmul(left, right):
    columns = tuple(zip(*right))
    return [[vector_product(row, column) for column in columns] for row in left]


def signed_columns(gram, sites):
    """Get one representative of each opposite cube-column pair in the Gram span."""
    basis = row_basis(gram)
    if len(basis) != sites:
        raise ValueError("Gram rank differs from the supplied site count")
    submatrix = [[gram[i][j] for j in basis] for i in basis]
    coordinates = matmul([[row[j] for j in basis] for row in gram], invert(submatrix))
    representatives = []
    # The basis values form opposite pairs; choosing the first +1 visits each once.
    for suffix in product((-1, 1), repeat=sites - 1):
        b = (1,) + suffix
        x = tuple(vector_product(row, b) for row in coordinates)
        if all(value in (-1, 1) for value in x):
            representatives.append(tuple(map(int, x)))
    if len(representatives) != sites:
        raise ValueError("The Gram span has additional cube directions")
    rows = tuple(zip(*representatives))
    if any(vector_product(rows[i], rows[j]) != g
           for i, row in enumerate(gram) for j, g in enumerate(row)):
        raise ValueError("Candidate sign columns do not realize the Gram matrix")
    return basis, rows


def pair_counts(alignment):
    """Counts indexed by (leaf i, leaf j); includes diagonal pairs for convenience."""
    return {(i, j): Counter(zip(row, other, strict=True))
            for i, row in enumerate(alignment) for j, other in enumerate(alignment)}


def decode(tables, leaves, sites, letters):
    """Return the rows in a canonical recovered site order, or raise ValueError."""
    marginals = [
        [tables[i, i].get((a, a), 0) for a in range(letters)]
        for i in range(leaves)
    ]
    gram = [
        [4 * tables[i, j].get((0, 0), 0) - 2 * marginals[i][0] - 2 * marginals[j][0] + sites
         for j in range(leaves)]
        for i in range(leaves)
    ]
    basis, rows = signed_columns(gram, sites)
    basis_inverse = invert([rows[j] for j in basis])
    moved = [2 * marginals[j][0] - sites for j in basis]
    signs = [vector_product(row, moved) for row in basis_inverse]
    if any(value not in (-1, 1) for value in signs):
        raise ValueError("Candidate sign columns do not realize the observed marginals")
    basis_inverse = [[a * value for value in row]
                     for a, row in zip(signs, basis_inverse, strict=True)]
    alignment = []
    for i in range(leaves):
        masks = []
        for a in range(letters):
            cross = [2 * tables[j, i].get((0, a), 0) - marginals[i][a] for j in basis]
            bits = tuple(vector_product(row, cross) for row in basis_inverse)
            if any(value not in (0, 1) for value in bits):
                raise ValueError("A recovered indicator row is not binary")
            masks.append(bits)
        recovered = []
        for bits in zip(*masks):
            if sum(bits) != 1:
                raise ValueError("Invalid combination of state indicators")
            recovered.append(bits.index(1))
        alignment.append(tuple(recovered))
    alignment = tuple(zip(*sorted(zip(*alignment))))
    if pair_counts(alignment) != tables:
        raise ValueError("Candidate alignment does not realize the pairwise counts")
    return alignment
