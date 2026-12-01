"""Compare the recurrences against unordered Ewens profile masses."""

from collections import Counter, defaultdict
from fractions import Fraction
from math import factorial, prod
from entropy import probabilities, product_key, weight


def partitions(n, start=1):
    if n == 0:
        yield ()
    for j in range(start, n + 1):
        for tail in partitions(n - j, j):
            yield (j, *tail)


def check(n):
    histogram = defaultdict(Counter)
    observations = {}
    for profile in partitions(n):
        sizes = Counter(profile)
        denominator = prod(j**a * factorial(a) for j, a in sizes.items())
        k, h = len(profile), product_key(profile)
        histogram[k][h] += Fraction(factorial(k), denominator)
        observations[k, h] = profile
    for k, row in histogram.items():
        z = sum(row.values())
        assert weight(k, n) == z
        prefix = Fraction(0)
        for h, mass in sorted(row.items()):
            upper = (prefix + mass) / z
            lower = (z - prefix) / z
            assert probabilities(observations[k, h]) == (mass / z, lower, upper)
            prefix += mass


if __name__ == "__main__":
    for n in range(1, 21):
        check(n)
        weight.cache_clear()
    assert probabilities([2, 4]) == (Fraction(45, 137), Fraction(117, 137), Fraction(65, 137))
    assert product_key([2, 2, 2, 2, 2, 6]) == product_key([1, 1, 3, 3, 4, 4]) == 47775744
    print("All entropy masses and both tails agree for every profile through 20 observations.")
