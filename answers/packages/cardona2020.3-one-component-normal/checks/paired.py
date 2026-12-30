"""Exact paired-mark table with factorial and binomial coefficients."""

from functools import lru_cache
from math import comb, factorial


@lru_cache(maxsize=None)
def rising(n, j):
    return factorial(n + j - 1) // factorial(n - 1)


def paired_table(m, k):
    """Index cells by ordinary leaves and pairs of marks."""
    if min(m, k) < 0:
        raise ValueError("Both maxima must be nonnegative.")
    table = []
    summands = 0
    for o in range(m + 1):
        row = []
        for d in range(k + 1):
            value = int(o == 1 and d == 0)
            for a in range(1, o):
                for left in range(d + 1):
                    weight = comb(o - 1, a - 1) * comb(d, left)
                    for right in range(d - left + 1):
                        cross = d - left - right
                        lval = table[a][left] * rising(2 * (a + left) - 1, cross)
                        rval = table[o - a][right] * rising(2 * (o - a + right) - 1, cross)
                        value += weight * comb(d - left, right) * lval * rval
                        summands += 1
            row.append(value)
        table.append(row)
    assert summands == comb(m, 2) * comb(k + 3, 3)
    return table


def paired_count(n, k):
    if not 0 <= k <= n:
        return 0
    return comb(n, k) * paired_table(n - k, k)[n - k][k]


def adjacent(k):
    """All-taxon graph count with three ordinary leaves."""
    return 3 * comb(k + 3, 3) * sum(
        comb(k, j) * factorial(k - j) ** 2 * factorial(j) ** 2 * comb(k + j + 2, k - j)
        for j in range(k + 1)
    )
