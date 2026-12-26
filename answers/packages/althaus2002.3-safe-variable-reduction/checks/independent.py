"""Direct column and rational arithmetic checks for the finite certificates."""

from fractions import Fraction
from itertools import groupby, product
from random import Random

from verify import all_labels, bound, canonical_pair_dp, ordered_columns


def column_labels(columns, i, j):
    """Read match variables and maximal unpaired residue intervals."""
    index_i = index_j = 0
    free_i, free_j = [], []
    for column in columns:
        index_i += column[i]
        index_j += column[j]
        if column[i] and column[j]:
            yield "match", index_i, index_j
        elif column[i]:
            free_i.append(index_i)
        elif column[j]:
            free_j.append(index_j)
    for side, free in (("left", free_i), ("right", free_j)):
        for _, run in groupby(enumerate(free), key=lambda entry: entry[1] - entry[0]):
            positions = tuple(index for _, index in run)
            yield side, positions[0], positions[-1]


def check_column_cuts():
    lengths = (3, 2, 2)
    pairs = ((0, 1), (0, 2), (1, 2))
    rng = Random(62)
    for _ in range(3):
        scores = [{key: rng.randrange(-8, 7) for key in all_labels(lengths[i], lengths[j])}
                  for i, j in pairs]
        caps = {(a, b): bound(lengths, scores, (a, b))
                for a in range(1, lengths[0] + 1) for b in range(1, lengths[1] + 1)}
        separate = sum(canonical_pair_dp(lengths[i], lengths[j], weights)[0]
                       for (i, j), weights in zip(pairs, scores))
        for column_path in ordered_columns(lengths):
            variables = [tuple(column_labels(column_path, i, j)) for i, j in pairs]
            value = sum(sum(weights[key] for key in terms)
                        for weights, terms in zip(scores, variables))
            for kind, a, b in variables[0]:
                if kind == "match":
                    assert value <= caps[a, b] <= separate


def check_opposing_runs():
    # The two private middle residues are needed even with four residues per row.
    scores = {key: (-100 if key[0] == "match" else -1) for key in all_labels(4, 4)}
    for i in (1, 3, 4):
        scores["match", i, i] = 5
    optimum = canonical_pair_dp(4, 4, scores)[0]
    literal_scores = []
    restricted_scores = []
    for columns in ordered_columns((4, 4)):
        labels = tuple(column_labels(columns, 0, 1))
        value = sum(scores[key] for key in labels)
        literal_scores.append(value)
        matches = tuple((i, j) for kind, i, j in labels if kind == "match")
        limits = ((0, 0), *matches, (5, 5))
        if all(i1 == i0 + 1 or j1 == j0 + 1 for (i0, j0), (i1, j1) in zip(limits, limits[1:])):
            restricted_scores.append(value)
    assert optimum == max(literal_scores) == 13
    assert max(restricted_scores) < optimum


def check_box():
    # Supplied points satisfy one inequality and one equality. The equality
    # multiplier is allowed either sign, and the forced coordinate correction
    # is tested on exact endpoints.
    for c, multiplier, equality_multiplier in product(
        ((5, 4, -2), (-1, -3, 7)), (0, Fraction(3, 2), 10), (-10, 0, 10)
    ):
        residual = (c[0] - multiplier, c[1] - multiplier - equality_multiplier,
                    c[2] - equality_multiplier)
        upper = multiplier + equality_multiplier + sum(max(0, r) for r in residual)
        for b in (Fraction(0), Fraction(1, 2), Fraction(1)):
            for a in (Fraction(0), (1 - b) / 2, 1 - b):
                x = (a, b, 1 - b)
                value = sum(c_i * x_i for c_i, x_i in zip(c, x))
                assert value <= upper
                for i, x_i in enumerate(x):
                    if x_i == 1:
                        assert value <= upper - max(0, -residual[i])


if __name__ == "__main__":
    check_column_cuts()
    check_opposing_runs()
    check_box()
