"""Finite checks of signed circular moves, rank and edge reconstruction."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
from math import comb, exp, isclose, log
from random import Random


def reverse(word):
    return tuple(-x for x in reversed(word))


def canonical(word):
    if -1 in word:
        word = reverse(word)
    i = word.index(1)
    return word[i:] + word[:i]


def parity(word):
    tail = canonical(word)[1:]
    negative = sum(x < 0 for x in tail) % 2
    order = sum(abs(a) > abs(b) for a, b in combinations(tail, 2)) % 2
    return negative + 2 * order


def reverse_bit(length):
    return comb(length, 2) % 2


def inverted_bits(a, b):
    swap = a * b % 2
    return ((a % 2) + 2 * (swap ^ reverse_bit(a)),
            (b % 2) + 2 * (swap ^ reverse_bit(b)),
            ((a + b) % 2) + 2 * (reverse_bit(a) ^ reverse_bit(b)))


def verify_moves():
    count = 0
    rng = Random(20028)
    for m in range(2, 7):
        if m <= 4:
            words = [(1,) + tuple(x * s for x, s in zip(perm, signs))
                     for perm in permutations(range(2, m + 2))
                     for signs in product((-1, 1), repeat=m)]
        else:
            words = [(1,) + tuple(x * rng.choice((-1, 1))
                                 for x in rng.sample(range(2, m + 2), m))
                     for _ in range(100)]
        for word in words:
            tail = word[1:]
            initial = parity(word)
            for i, j in combinations(range(m + 1), 2):
                a, b = tail[i:j], tail[j:] + (1,) + tail[:i]
                assert canonical(reverse(a) + b) == canonical(a + reverse(b))
                assert initial ^ parity(reverse(a) + b) == (len(a) % 2) + 2 * reverse_bit(len(a))
                count += 1
            for i, j, k in combinations(range(m + 1), 3):
                a, b, c = tail[i:j], tail[j:k], tail[k:] + (1,) + tail[:i]
                assert initial ^ parity(b + a + c) == 2 * (len(a) * len(b) % 2)
                actual = tuple(initial ^ parity(w) for w in (
                    b + reverse(a) + c, reverse(b) + a + c, b + a + reverse(c)))
                assert actual == inverted_bits(len(a), len(b))
                count += 4
    return count


def flip_counts(m):
    i = Counter()
    t = Counter()
    x = Counter()
    for length in range(1, m + 1):
        i[length % 2 + 2 * reverse_bit(length)] += m + 1 - length
    for a in range(1, m):
        for b in range(1, m + 1 - a):
            freq = m + 1 - a - b
            t[2 * (a * b % 2)] += freq
            for bits in inverted_bits(a, b):
                x[bits] += freq
    return i, t, x


def matrix(m):
    masks = (1, 2, 3)
    return [tuple(Fraction(sum(n for flip, n in row.items()
                               if (flip & mask).bit_count() % 2), row.total())
                  for row in flip_counts(m))
            for mask in masks]


def verify_rank():
    maximum_deviation = 0
    cases = list(range(2, 71)) + [100, 127, 256, 512]
    for m in cases:
        (p, zero, px), (b, q, c), (d, qt, e) = matrix(m)
        separation = (d - b) - (e - c)
        exact = Fraction(4 * sum(range(m - 1, 0, -4)), (m - 1) * comb(m + 1, 2))
        assert p == px and p > 0 and zero == 0 and q == qt and q > 0
        assert separation == exact and exact > 0 and b > 0 and c > 0
        assert p * q * separation > 0
        maximum_deviation = max(maximum_deviation, abs(p - Fraction(1, 2)) * m,
                                abs(b - Fraction(1, 2)) * m, abs(c - Fraction(1, 2)) * m,
                                abs(d - Fraction(1, 2)) * m, abs(e - Fraction(1, 2)) * m)
    return len(cases), maximum_deviation


def expected_state_distribution(counts, mean):
    one_event = [counts[flip] / counts.total() for flip in range(4)]
    current = [1., 0., 0., 0.]
    weight = exp(-mean)
    total = [weight, 0., 0., 0.]
    for step in range(1, 50):
        current = convolve(current, one_event)
        weight *= mean / step
        for i in range(4):
            total[i] += weight * current[i]
    return total


def convolve(first, second):
    return [sum(first[a] * second[a ^ i] for a in range(4)) for i in range(4)]


def recover(row, lengths):
    (p, _, _), (b, q, c), (d, _, e) = row
    s = lengths[0] / p
    i = (lengths[2] - lengths[1] - (e - c) * s) / ((d - b) - (e - c))
    x = s - i
    return i, (lengths[1] - b * i - c * x) / q, x


def verify_quartet():
    # Leaves 0,1 meet at vertex 4. Leaves 2,3 meet at vertex 5.
    expected = [(0.8, 0.0, 0.1), (0.12, 0.34, 0.1), (0.0, 0.6, 0.0),
                (0.2, 0.0, 0.4), (0.0, 0.41, 0.0)]
    for m in (2, 3, 4, 5, 10, 19, 37):
        counts = flip_counts(m)
        laws = []
        for means in expected:
            edge = [1., 0., 0., 0.]
            for counts_k, theta in zip(counts, means, strict=True):
                edge = convolve(edge, expected_state_distribution(counts_k, theta))
            laws.append(edge)
        d = {}
        for a, b in combinations(range(4), 2):
            edges = [a, b] if a // 2 == b // 2 else [a, b, 4]
            path = [1., 0., 0., 0.]
            for edge in edges:
                path = convolve(path, laws[edge])
            for j, mask in enumerate((1, 2, 3)):
                moment = sum(x * (-1)**((i & mask).bit_count()) for i, x in enumerate(path))
                d[a, b, j] = d[b, a, j] = -log(moment) / 2
        assert d[0, 1, 1] + d[2, 3, 1] < d[0, 2, 1] + d[1, 3, 1]
        assert d[0, 1, 1] + d[2, 3, 1] < d[0, 3, 1] + d[1, 2, 1]
        for a in range(5):
            lengths = []
            for j in range(3):
                if a == 4:
                    lengths.append((d[0, 2, j] + d[1, 3, j] - d[0, 1, j] - d[2, 3, j]) / 2)
                else:
                    b = a ^ 1
                    c = 2 if a < 2 else 0
                    lengths.append((d[a, b, j] + d[a, c, j] - d[b, c, j]) / 2)
            estimate = recover(matrix(m), lengths)
            assert all(isclose(x, y, abs_tol=1e-10) for x, y in zip(estimate, expected[a]))


if __name__ == "__main__":
    print(f"{verify_moves()} explicit circular moves")
    cases, deviation = verify_rank()
    print(f"{cases} exact rank and separation checks, largest scaled column deviation {deviation}")
    verify_quartet()
    print("Recovered seven quartet mixtures from independent categorical convolutions")
