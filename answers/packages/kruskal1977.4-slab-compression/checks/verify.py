#!/usr/bin/env python3
"""Enumerate binary matrices and measure the ranks of their actual products."""
from itertools import product


def rank(vectors):
    pivots = {}
    for vector in vectors:
        while vector:
            bit = vector.bit_length() - 1
            if bit not in pivots:
                pivots[bit] = vector
                break
            vector ^= pivots[bit]
    return len(pivots)


def image(row_masks, column):
    return sum((((row & column).bit_count() % 2) << j) for j, row in enumerate(row_masks))


def check():
    cases = 0
    for i in range(4):
        vectors = range(2**i)
        for m in range(i + 1):
            maps = [tuple(image(rows, v) for v in vectors)
                    for rows in product(vectors, repeat=m) if rank(rows) == m]
            for outputs in range(4):
                for cols in product(vectors, repeat=outputs):
                    r = rank(cols)
                    lengths = {rank(t[v] for v in cols) for t in maps}
                    expected = set(range(max(0, r - (i - m)), min(r, m) + 1))
                    assert lengths == expected, (i, m, cols, lengths, expected)
                    cases += 1
    print(f"Verified {cases} binary matrix and target-dimension cases.")


if __name__ == "__main__":
    check()
