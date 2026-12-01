"""Exact width of a full rooted binary tree under uniform labelled or Yule sampling."""

from argparse import ArgumentParser
from fractions import Fraction
from functools import cache
from math import comb, factorial


def normalizer(n, model):
    return comb(2 * n - 2, n - 1) // n if model == "uniform" else factorial(n - 1)


def split_cdf(n, cap, model):
    """Weight of trees whose largest number of internal nodes at one level is <= cap."""
    if n < 1 or model not in ("yule", "uniform"):
        raise ValueError("positive leaf count and yule or uniform model required")

    @cache
    def next_level(pending, children):
        if len(children) > cap:
            return 0
        if not pending:
            return start(children)
        size = pending[-1]
        rest = pending[:-1]
        weight = 0
        for left in range(1, size // 2 + 1):
            right = size - left
            ways = comb(size - 2, left - 1) if model == "yule" else 1
            if left != right:
                ways *= 2
            new_children = tuple(sorted(children + tuple(x for x in (left, right) if x > 1)))
            weight += ways * next_level(rest, new_children)
        return weight

    @cache
    def start(parts):
        if not parts:
            return 1
        return 0 if len(parts) > cap else next_level(parts, ())

    result = start(()) if n == 1 else start((n,))
    next_level.cache_clear()
    start.cache_clear()
    return result


def uniform_cdf(n, cap):
    """Catalan count, using only the number of occupied slots and remaining forks."""
    @cache
    def ways(slots, forks):
        if forks == 0:
            return 1
        return sum(comb(slots, i) * ways(2 * i, forks - i)
                   for i in range(1, min(slots, cap, forks) + 1))
    return ways(1, n - 1)


def width_law(n, model):
    if n < 1 or model not in ("yule", "uniform"):
        raise ValueError("positive leaf count and yule or uniform model required")
    if n == 1:
        return {1: 1}
    distribution = {}
    previous = 0
    for cap in range(1, n // 2 + 1):
        weight = uniform_cdf(n, cap) if model == "uniform" else split_cdf(n, cap, model)
        if weight > previous:
            distribution[2 * cap] = weight - previous
        previous = weight
    assert previous == normalizer(n, model)
    return distribution


def moments(distribution):
    total = sum(distribution.values())
    mean = Fraction(sum(w * count for w, count in distribution.items()), total)
    second = Fraction(sum(w * w * count for w, count in distribution.items()), total)
    return mean, second - mean * mean


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("leaves", type=int)
    cli.add_argument("model", choices=("yule", "uniform"))
    args = cli.parse_args()
    print(*moments(width_law(args.leaves, args.model)), sep="\n")
