"""Exact synthetic tests of overlapping stem scans and their score weights."""

from collections import Counter
from decimal import Decimal, localcontext
from fractions import Fraction as Q
from itertools import product
from math import prod

from verify import one_center_survivors


def add(first, second):
    return ((first // 2 + second // 2) % 2) * 2 + (first % 2 + second % 2) % 2


def center_classes(word, center, depth):
    feasible = min(depth, center - 1, len(word) - center - 2)
    return tuple(add(word[center - d], word[center + d]) for d in range(2, 2 + feasible))


def check_pair_independence():
    counts = Counter()
    for word in product(range(4), repeat=8):
        counts[center_classes(word, 3, 2), center_classes(word, 4, 2)] += 1
    assert len(counts) == 4**4
    assert set(counts.values()) == {4**4}
    # These three centers share a triangle of endpoints, so joint independence fails.
    for letters in product(range(4), repeat=3):
        word = [0] * 9
        for i, label in zip((0, 4, 8), letters):
            word[i] = label
        a = center_classes(word, 2, 3)[0]
        b = center_classes(word, 4, 3)[2]
        c = center_classes(word, 6, 3)[0]
        assert add(add(a, b), c) == 0


def likelihoods(word, depth, odds):
    length = len(word)
    p = Q(length, length + 2)
    normalizer = numerator = Q()
    scan = []
    for width in range(1, depth + 1):
        fragment_count = depth - width + 1
        width_factor = p ** -(2 * width + 3)
        for lo in range(length - 2 * width - 2):
            score = prod(odds[add(word[lo + i], word[lo + 2 * width + 2 - i])]
                         for i in range(width))
            scan.append(width_factor * score)
            numerator += fragment_count * width_factor * score
            normalizer += fragment_count * width_factor
    return numerator / normalizer, max(scan)


def check_finite_scores():
    length, m = 8, 2
    odds = (Q(7, 4), Q(3, 2), Q(1, 2), Q(1, 4))
    observed = Counter()
    likelihood = Q()
    for word in product(range(4), repeat=length):
        inside, max_score = likelihoods(word, m, odds)
        likelihood += inside
        observed[max_score] += 1
    assert likelihood == 4**length

    def decimal(x):
        return Decimal(x.numerator) / Decimal(x.denominator)

    with localcontext() as ctx:
        ctx.prec = 80
        n = length - 2 * m - 2
        for threshold in sorted(observed):
            h = 1 - one_center_survivors(m, length, threshold, odds)
            cdf = Q(sum(count for score, count in observed.items() if score <= threshold), 4**length)
            bound = min(1, n * (8 * m + 9) * h**2 + (2 * m + 2) * h)
            error = abs(decimal(cdf) - (-decimal(n * h)).exp())
            assert error <= decimal(Q(bound)) + Decimal("1e-75")

    # Exact equality with the one-center cut is counted as survival.
    p = Q(length, length + 2)
    cuts = {p**-7 * odds[0]**2, p**-5 * odds[1], Q(0)}
    paths = tuple(product(range(4), repeat=m))
    for cut in cuts:
        survivors = sum(all(p**-(2*j+3) * prod(odds[g] for g in labels[:j]) <= cut
                            for j in range(1, m + 1)) for labels in paths)
        assert one_center_survivors(m, length, cut, odds) == Q(survivors, 4**m)


if __name__ == "__main__":
    check_pair_independence()
    check_finite_scores()
    print("PASS: overlapping-center laws, triangular dependence, exact score mean and finite calibration")
