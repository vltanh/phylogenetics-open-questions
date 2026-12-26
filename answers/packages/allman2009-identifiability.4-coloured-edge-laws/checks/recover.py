"""Recover an edge-colour block model from exact star marginals."""

from itertools import combinations, combinations_with_replacement
from math import prod

from sympy import Matrix, diag, zeros


def words_of_length(colors, depth):
    return list(combinations_with_replacement(range(colors), depth))


def evaluation_matrix(words, signatures):
    return Matrix([[prod(signature[color] for color in word) for signature in signatures]
                   for word in words])


def decode(words, first, same_center, added_spoke, joined, classes):
    """Return priors and edge-law matrices up to one permutation of groups."""
    rows = list(same_center.rref()[1])
    if len(rows) != classes:
        raise ValueError("Star moment rank differs from the number of groups")
    gram_inverse = same_center.extract(rows, rows).inv()
    operators = [matrix.extract(rows, rows) * gram_inverse for matrix in added_spoke]
    colors = len(operators)
    forbidden = (colors - 1) * classes * (classes - 1) // 2
    for t in range(forbidden + 1):
        separated = sum((t ** c * matrix for c, matrix in enumerate(operators)), zeros(classes))
        modes = separated.eigenvects()
        if len(modes) == classes:
            eigenbasis = Matrix.hstack(*(vectors[0] for _, _, vectors in modes))
            break
    else:
        raise ValueError("No simple joint spectrum")
    inverse = eigenbasis.inv()
    signatures = list(zip(*[(inverse * M * eigenbasis).diagonal() for M in operators],
                          strict=True))
    values = evaluation_matrix([words[i] for i in rows], signatures)
    priors = values.inv() * first.extract(rows, [0])
    inverse = (values * diag(*priors)).inv()
    laws = [inverse * matrix.extract(rows, rows) * inverse.T for matrix in joined]
    return priors, laws


def same_parameters(priors, laws, inferred):
    """Match the inferred and original models by their full colour signatures."""
    got_priors, got_laws = inferred

    def signatures(weights, matrices):
        return list(zip(*(matrix * weights for matrix in matrices), strict=True))

    original = signatures(priors, laws)
    got = signatures(got_priors, got_laws)
    order = [got.index(vector) for vector in original]
    return (got_priors.extract(order, [0]) == priors and
            all(a == b.extract(order, order) for a, b in zip(laws, got_laws, strict=True)))
