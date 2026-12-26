"""Exact arithmetic kernels for thresholded consistency and profile pairing."""

from fractions import Fraction


def threshold(matrix, cutoff):
    """Store a dense two-sequence posterior as ordered sparse rows."""
    if cutoff <= 0:
        raise ValueError("cutoff must be positive")
    return [
        {j: value for j, value in enumerate(row) if value >= cutoff}
        for row in matrix
    ]


def transpose(rows, number_of_columns):
    result = [{} for _ in range(number_of_columns)]
    for i, row in enumerate(rows):
        for j, value in row.items():
            result[j][i] = value
    return result


def consistency_step(posteriors, lengths, cutoff):
    """Apply the simultaneous MXSCARNA support mask and threshold once.

    The keys are unordered population pairs stored as (x, y) with x < y.
    The values contain only entries retained by the previous cutoff.
    """
    if cutoff <= 0:
        raise ValueError("cutoff must be positive")
    number = len(lengths)
    oriented = dict(posteriors)
    for (x, y), rows in posteriors.items():
        oriented[y, x] = transpose(rows, lengths[y])

    result = {}
    for (x, y), rows in posteriors.items():
        # Allocate only the previous support. The full product is masked to it.
        numerator = [{j: 2 * value for j, value in row.items()} for row in rows]
        for z in range(number):
            if z in (x, y):
                continue
            for i, row in enumerate(oriented[x, z]):
                for k, left in row.items():
                    for j, right in oriented[z, y][k].items():
                        if j in numerator[i]:
                            numerator[i][j] += left * right
        result[x, y] = [
            {
                j: Fraction(value) / number
                for j, value in row.items()
                if value >= number * cutoff
            }
            for row in numerator
        ]
    return result


def profile_pairing(mappings, pair_lists, cutoff=0, min_column_separation=1):
    """Return the averaged profile BPP matrix over ordered column pairs.

    mappings converts ungapped residue index to profile column, for each row.
    Each base-pair list contains one nonzero record per ordered pair i < j.
    The optional filters model the different profile uses in MXSCARNA.
    """
    result = {}
    for columns, pairs in zip(mappings, pair_lists, strict=True):
        for (i, j), probability in pairs.items():
            if probability >= cutoff and columns[j] - columns[i] >= min_column_separation:
                key = columns[i], columns[j]
                result[key] = result.get(key, 0) + probability
    return {key: Fraction(value) / len(mappings) for key, value in result.items()}
