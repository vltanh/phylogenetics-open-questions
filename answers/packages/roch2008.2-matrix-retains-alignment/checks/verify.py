"""Replay exact reconstruction, sign ambiguity and a rejected input."""

from collections import Counter
from random import Random

from decode import decode, pair_counts, signed_columns, vector_product


def generate(rng, letters, leaves, sites):
    rows = []
    for i in range(leaves):
        row = []
        for j in range(sites):
            # Heterogeneous conditional emission laws with each color supported.
            weights = [1] * letters
            weights[(i + j) % letters] += (i + 5 * j) % 17
            row.append(rng.choices(range(letters), weights)[0])
        rows.append(tuple(row))
    return tuple(rows)


def main():
    rng = Random(20261203)
    trials = 0
    for letters in (2, 3, 4, 6):
        for sites in (1, 2, 4, 6):
            for _ in range(4):
                leaves = 54 + 7 * sites
                original = generate(rng, letters, leaves, sites)
                recovered = decode(pair_counts(original), leaves, sites, letters)
                assert Counter(zip(*original)) == Counter(zip(*recovered))
                if letters == 2:
                    rows = [tuple(2 * (a == 0) - 1 for a in row) for row in original]
                    gram = [[vector_product(row, other) for other in rows] for row in rows]
                    _, recovered_signs = signed_columns(gram, sites)
                    def orbits(matrix):
                        return {min(col, tuple(-a for a in col)) for col in zip(*matrix)}
                    assert orbits(rows) == orbits(recovered_signs)
                trials += 1
    try:
        signed_columns([[4 * (i == j) for j in range(4)] for i in range(4)], 4)
    except ValueError as error:
        assert "additional cube" in str(error)
    else:
        raise AssertionError("A full four-dimensional cube has additional directions")
    print(f"{trials} exact multistate alignment recoveries, binary Hamming checks, and a rejected cube")


if __name__ == "__main__":
    main()
