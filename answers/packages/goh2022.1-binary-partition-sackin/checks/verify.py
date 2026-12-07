"""Exact dyadic sums, the source recurrence, and explicit unordered shapes."""
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import product
from math import comb, factorial, prod


def partitions(remaining, level):
    if level == 0:
        yield (remaining,)
        return
    size = 2**level
    for count in range(remaining // size + 1):
        for tail in partitions(remaining - count * size, level - 1):
            yield tail + (count,)


def weight(counts, exponents):
    result = Fraction(1)
    for i, count in enumerate(counts):
        shift = sum(2**a * value for a, value in enumerate(exponents[:i + 1]))
        shift += sum(2**(a + 1) * value for a, value in enumerate(counts[:i]))
        exponent = Fraction(shift, 2**i)
        result *= prod(exponent + 2*t for t in range(count)) / Fraction(factorial(count))
    return result


@cache
def coefficient(size, exponents):
    return sum(weight(counts, exponents)
               for counts in partitions(size, max(0, size.bit_length() - 1)))


def sackin(n):
    answer = Fraction(0)
    for j in range(n.bit_length()):
        remainder = n - 2**j
        exponents = [1] * (j + 1)
        answer -= coefficient(remainder, tuple(exponents))
        for i in range(j + 1):
            exponents[i] += 1
            answer += coefficient(remainder, tuple(exponents))
            exponents[i] -= 1
    return answer


def compositions(total, length):
    if length == 1:
        yield (total,)
        return
    for first in range(total + 1):
        for tail in compositions(total - first, length - 1):
            yield (first,) + tail


def depth_count(n, depth):
    answer = Fraction(0)
    for j in range(min(n.bit_length(), depth + 1)):
        for ks in compositions(depth - j, j + 1):
            for vs in product(*(range(k + 1) for k in ks)):
                signed = (-1)**sum(vs) * prod(comb(k, v) for k, v in zip(ks, vs))
                answer += signed * coefficient(n - 2**j, tuple(-v for v in vs))
    return answer


def source(limit):
    shapes, totals = [0, 1], [0, 0]
    for n in range(2, limit + 1):
        count = sum(shapes[k] * shapes[n-k] for k in range(1, (n+1)//2))
        if n % 2 == 0:
            b = shapes[n//2]
            count += b * (b+1)//2
        shapes.append(count)
        total = n*count + sum(totals[k]*shapes[n-k] for k in range(1, n))
        totals.append(total + (totals[n//2] if n % 2 == 0 else 0))
    return totals


@cache
def trees(n):
    if n == 1:
        return frozenset({()})
    return frozenset(tuple(sorted((a, b))) for i in range(1, n//2 + 1)
                     for a in trees(i) for b in trees(n-i))


def leaf_depths(tree, depth=0):
    if tree == ():
        yield depth
    else:
        for child in tree:
            yield from leaf_depths(child, depth + 1)


if __name__ == "__main__":
    reference = source(50)
    for n in range(1, 51):
        assert sackin(n) == reference[n], n
    for n in range(1, 12):
        histogram = Counter(d for tree in trees(n) for d in leaf_depths(tree))
        for d in range(n + 1):
            assert depth_count(n, d) == histogram[d], (n, d)
        assert sum(d*c for d, c in histogram.items()) == sackin(n)
    print("Sackin totals match source recurrence for 1..50.")
    print("All depth counts for d=0..n match direct shape enumeration for 1..11.")
    print("Totals for 1..12:", reference[1:13])
