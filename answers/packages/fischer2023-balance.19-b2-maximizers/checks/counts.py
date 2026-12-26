"""Exact counts for unlabelled, non-plane B2-maximizing trees."""
from functools import cache
from math import comb, isqrt


@cache
def divisors(n):
    factors = set()
    for i in range(1, isqrt(n) + 1):
        if n % i == 0:
            factors.update((i, n // i))
    return tuple(sorted(factors - {1}))


@cache
def arbitrary(n, height=None):
    """Optional upper bound on height (number of edges)."""
    if n <= 0 or (height is not None and height < 0):
        raise ValueError("expected positive n and nonnegative height")
    if n == 1 or height == 0:
        return int(n == 1)
    child_height = None if height is None else height - 1
    return sum(comb(arbitrary(n // d, child_height) + d - 1, d)
               for d in divisors(n))


def binary(n):
    """Binomial-basis formula, evaluated via its finite differences at small heights."""
    if n <= 0:
        raise ValueError("expected a positive leaf count")
    h = n.bit_length() - 1
    base = 1 << h
    k = min(n - base, 2 * base - n)
    if k == 0:
        return 1
    p = [1, 1] + [0] * (k - 1)
    column = []
    for t in range(min(k - 1, h) + 1):
        column.append(p[k])
        if t == min(k - 1, h):
            break
        p = [(sum(p[j] * p[i-j] for j in range(i+1))
              + (p[i//2] if i % 2 == 0 else 0)) // 2 for i in range(k+1)]
    if h < k:
        return column[-1]
    total = 0
    for r in range(k):
        total += comb(h, r) * column[0]
        column = [b-a for a, b in zip(column, column[1:])]
    return total
