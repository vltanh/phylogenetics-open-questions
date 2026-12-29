"""Independent checks of the rank recurrences, finite sums, residues and escape bounds."""
from collections import defaultdict
from fractions import Fraction as F
from functools import cache
from math import comb


@cache
def minimum(n):
    if n == 1:
        return 1
    return comb(minimum((n + 1) // 2), 2) + minimum(n // 2) + 1


@cache
def maximum(n):
    return 1 if n == 1 else 2 + comb(maximum(n - 1), 2)


@cache
def ranks(n):
    if n == 1:
        return {1}
    return {comb(max(a, b), 2) + min(a, b) + 1 for i in range(1, n // 2 + 1)
            for a in ranks(i) for b in ranks(n - i)}


def multiply(a, b):
    result = defaultdict(F)
    for (i, j), u in a.items():
        for (s, t), v in b.items():
            result[i + s, j + t] += u * v
    return result


ex = {(2, 0): F(1, 2), (1, 0): F(3, 2), (0, 0): 1}
ey = {(j, i): v for (i, j), v in ex.items()}
odd = {(0, 2): F(1, 2), (0, 1): F(1, 2), (1, 0): 1, (0, 0): 1}


@cache
def kernel(bit, s, t):
    result = {(0, 0): 1}
    p, q = (odd, ey) if bit == "1" else (ex, odd)
    for _ in range(s):
        result = multiply(result, p)
    for _ in range(t):
        result = multiply(result, q)
    return result


def finite_sum(n):
    terms = {(1, 0): 1}
    for bit in reversed(bin(n)[3:]):
        result = defaultdict(F)
        for (s, t), v in terms.items():
            for pair, u in kernel(bit, s, t).items():
                result[pair] += v * u
        terms = result
    return sum(v for (s, _), v in terms.items() if s == 0)


def automaton(n, m):
    x, y = 0, 1
    half = pow(2, -1, m)
    for bit in bin(n)[3:]:
        z = ((y * y + y) * half + x + 1) % m
        if bit == "1":
            x, y = z, ((y * y + 3 * y + 2) * half) % m
        else:
            x, y = ((x * x + 3 * x + 2) * half) % m, z
    return (x + 1) % m


def escape_interval(x):
    c = F(11, 16)
    if x == F(3, 4):
        u = (x * x + c) ** 2 + c
        assert c < (2 * u - 1) * F(3, 16) + F(3, 16) ** 2
        assert u + F(3, 16) < (x + F(1, 2)) ** 4
    else:
        d = c / (2 * x - 1)
        assert x >= F(5, 4) and c < d * (2 * x - 1) + d ** 2 and d < F(1, 2)


if __name__ == "__main__":
    for n in range(1, 16):
        assert (min(ranks(n)), max(ranks(n))) == (minimum(n), maximum(n))
    for n in range(1, 48):
        assert finite_sum(n) + 1 == minimum(n)
    for n in range(2, 8):
        assert 2 + finite_sum(2 ** (n - 2)) == maximum(n)
    for n in range(1, 8193):
        for m in [3, 5, 9, 15, 31, 105]:
            assert automaton(n, m) == minimum(n) % m
        escape_interval(F(minimum(n), 2) + F(1, 4))
    for n in range(2, 16):
        escape_interval(F(maximum(n), 2) - F(1, 4))
    print("All shape ranks through 15, finite sum through 47, maximum sum through 7.")
    print("Six odd moduli and rational rounding enclosure through 8192, maximum enclosure through 15.")
