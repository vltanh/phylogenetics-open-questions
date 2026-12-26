"""Counts of unordered binary Sackin minimizers, with exact integer arithmetic."""

from argparse import ArgumentParser
from math import comb


def samples_through(k, last_height):
    row = [1, 1] + [0] * (k - 1)
    yield row[k]
    for _ in range(last_height):
        after = []
        for m in range(k + 1):
            ordered = sum(row[i] * row[m - i] for i in range(m + 1))
            diagonal = row[m // 2] if m % 2 == 0 else 0
            after.append((ordered + diagonal) // 2)
        row = after
        yield row[k]


def newton_coefficients(k):
    """Return the coefficients of binom(h,r) for k marked leaves, k >= 1."""
    if k < 1:
        raise ValueError("at least one mark is required")
    samples = list(samples_through(k, k - 1))
    coefficients = []
    while samples:
        coefficients.append(samples[0])
        samples = [b - a for a, b in zip(samples, samples[1:])]
    return coefficients


def orbit_count(height, k):
    if height < 0 or k < 0:
        raise ValueError("height and number of marks must be nonnegative")
    if k == 0:
        return 1
    if height < k:
        return list(samples_through(k, height))[-1]
    return sum(a * comb(height, r) for r, a in enumerate(newton_coefficients(k))
               if r <= height)


def sackin_minimizers(n):
    if n < 1:
        raise ValueError("the tree must have at least one leaf")
    height = n.bit_length() - 1
    capacity = 1 << height
    return orbit_count(height, min(n - capacity, 2 * capacity - n))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("leaves", type=int)
    print(sackin_minimizers(parser.parse_args().leaves))
