"""Certify ratio extrema against all labelled copying partitions by supporting lines."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations

from character_evidence import compare_with_complex_character, likelihood_interval


def labelled_partitions(length):
    if length == 0:
        yield ()
        return
    for prefix in labelled_partitions(length - 1):
        for block in range(max(prefix, default=-1) + 2):
            yield (*prefix, block)


def profiles(m):
    pairs = tuple(combinations(range(m), 2))
    return {
        (len(set(blocks)), F(sum(blocks[i] == blocks[j] for i, j in pairs), len(pairs)))
        for blocks in labelled_partitions(m)
    }


def witness_points(points, a, b, c):
    for k, z in points:
        if z == c:
            yield (a / b)**k
        for h, u in points:
            if z < c < u:
                t = (c - z) / (u - z)
                yield ((1 - t) * a**k + t * a**h) / ((1 - t) * b**k + t * b**h)


def support_line(points, a, b, c, endpoint, sign):
    lower, upper = [], []
    for k, z in points:
        difference = sign * (a**k - endpoint * b**k)
        if z == c:
            assert difference <= 0
        elif z > c:
            lower.append(difference / (z - c))
        else:
            upper.append(difference / (z - c))
    assert not lower or not upper or max(lower) <= min(upper)


if __name__ == "__main__":
    weak = F(17, 256), F(9, 256)
    points = profiles(6)
    assert Counter(k for k, _ in points) == {1: 1, 2: 3, 3: 3, 4: 2, 5: 1, 6: 1}
    for a, b in (weak, (F(4, 5), F(3, 5))):
        for c in (F(0), F(1, 5), F(1, 2), F(7, 10), F(1)):
            low, high = likelihood_interval(6, a, b, c)
            support_line(points, a, b, c, low, -1)
            support_line(points, a, b, c, high, 1)
            attainable = set(witness_points(points, a, b, c))
            assert low in attainable and high in attainable
    interval = likelihood_interval(6, *weak, F(1, 2))
    assert compare_with_complex_character(interval, interval[1] * 2, 2) == "no strict common choice"
    assert compare_with_complex_character(interval, interval[1] * 3, 2) == "robust B"
    assert compare_with_complex_character(interval, interval[0], 2) == "robust A"
    print("Labelled partitions verify endpoint attainment and supporting-line bounds.")
