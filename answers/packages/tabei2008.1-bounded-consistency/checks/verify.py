"""Cross-check the sparse kernels against independent dense exact formulas."""

from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "code"))
from bounded import consistency_step, profile_pairing, threshold


def matching_law(left, right, rng):
    """Convex mixture of strictly monotone partial alignments."""
    matrix = [[Q(0) for _ in range(right)] for _ in range(left)]
    for mass in (Q(1, 2), Q(1, 3), Q(1, 6)):
        size = rng.randrange(min(left, right) + 1)
        a = sorted(rng.sample(range(left), size))
        b = sorted(rng.sample(range(right), size))
        for i, j in zip(a, b):
            matrix[i][j] += mass
    return matrix


def dense_consistency(posteriors, lengths, cutoff):
    def entry(x, y, i, j):
        matrix = posteriors[min(x, y), max(x, y)]
        return matrix[i][j] if x < y else matrix[j][i]

    answer = {}
    for x, y in posteriors:
        matrix = [[Q(0) for _ in range(lengths[y])] for _ in range(lengths[x])]
        for i in range(lengths[x]):
            for j in range(lengths[y]):
                direct = entry(x, y, i, j)
                value = (
                    2 * direct
                    + sum(
                        entry(x, z, i, k) * entry(z, y, k, j)
                        for z, size in enumerate(lengths)
                        if z not in (x, y)
                        for k in range(size)
                    )
                ) / len(lengths)
                if direct and value >= cutoff:
                    matrix[i][j] = value
        answer[x, y] = matrix
    return answer


def check_mass(matrix, widths, cutoff):
    for axis in (matrix, list(zip(*matrix, strict=True))):
        for row in axis:
            assert sum(row) <= 1
            assert sum(x >= cutoff for x in row) <= widths


def check_consistency():
    rng = Random(32008)
    trials = 0
    for number in range(2, 6):
        for _ in range(30):
            lengths = [rng.randrange(1, 8) for _ in range(number)]
            for cutoff in (Q(1, 100), Q(1, 6), Q(1, 2)):
                dense = {
                    (x, y): matching_law(lengths[x], lengths[y], rng)
                    for x, y in combinations(range(number), 2)
                }
                sparse = {key: threshold(matrix, cutoff) for key, matrix in dense.items()}
                dense = {
                    (x, y): [
                        [row.get(j, Q(0)) for j in range(lengths[y])]
                        for row in rows
                    ]
                    for (x, y), rows in sparse.items()
                }
                for _ in range(2):
                    old_sparse = sparse
                    dense = dense_consistency(dense, lengths, cutoff)
                    sparse = consistency_step(sparse, lengths, cutoff)
                    assert sparse == {
                        key: threshold(matrix, cutoff) for key, matrix in dense.items()
                    }
                    for (x, y), matrix in dense.items():
                        check_mass(matrix, 1 // cutoff, cutoff)
                        assert all(
                            new.keys() <= old.keys()
                            for old, new in zip(old_sparse[x, y], sparse[x, y], strict=True)
                        )
                    trials += 1
    # A match can sit arbitrarily far from the coordinate diagonal.
    # Uniformly shifting one fixed residue among 100 possible targets attains cutoff width 100.
    width = 100
    flat = [[Q(1, width)] * width]
    assert len(threshold(flat, Q(1, width))[0]) == width
    column = threshold([list(row) for row in zip(*flat)], Q(1, width))
    assert sum(0 in row for row in column) == width
    for size in (10, 100, 1000):
        row = [Q(0)] * (size - 1) + [Q(1)]
        assert threshold([row], Q(1, 100)) == [{size - 1: 1}]
    print(f"{trials} exact dense/sparse consistency rounds matched")


def check_profiles():
    rng = Random(52008)
    trials = 0
    for width in range(5, 26):
        for _ in range(8):
            count = rng.randrange(1, 9)
            mappings = [
                sorted(rng.sample(range(width), rng.randrange(1, width + 1)))
                for _ in range(count)
            ]
            inverses = [{column: i for i, column in enumerate(row)} for row in mappings]
            pairs = [
                {
                    (i, j): Q(rng.randrange(1, 10), 100)
                    for i, j in combinations(range(len(row)), 2)
                    if j - i <= 3 and rng.randrange(2)
                }
                for row in mappings
            ]
            for cutoff, separation in ((0, 3), (Q(1, 20), 1)):
                expected = {}
                for p, q in combinations(range(width), 2):
                    if q - p < separation:
                        continue
                    total = Q(0)
                    for inv, probabilities in zip(inverses, pairs, strict=True):
                        value = probabilities.get((inv.get(p), inv.get(q)), 0)
                        if value >= cutoff:
                            total += value
                    if total:
                        expected[p, q] = total / count
                assert profile_pairing(mappings, pairs, cutoff, separation) == expected
                trials += 1
    # Leaf span one can become profile span 201 through inserted columns.
    assert profile_pairing([[0, 201], list(range(1, 201))], [{(0, 1): Q(1)}, {}]) == {
        (0, 201): Q(1, 2)
    }
    print(f"{trials} exact dense/sparse profile projections matched")


if __name__ == "__main__":
    check_consistency()
    check_profiles()
