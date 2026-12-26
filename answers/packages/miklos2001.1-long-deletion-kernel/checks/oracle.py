"""Exact finite-state uniformization checks for anonymous marker words."""

from collections import Counter
from fractions import Fraction as F
from math import factorial


BIRTH = F(1, 4)
STOP = F(2, 3)
DEATH = F(2, 5)
CONTINUE_DELETE = F(1, 3)
STEPS = 6


def total(length):
    return BIRTH * (length + 1) + DEATH * length


def rates(word, cap, clips):
    """An infinite geometric deletion law, with its tail merged only at a physical end."""
    moves = Counter()
    for j in range(len(word) + 1):
        for size in range(1, cap - len(word) + 1):
            moves[word[:j] + (0,) * size + word[j:]] += BIRTH * STOP * (1 - STOP) ** (size - 1)
    for j in range(len(word)):
        remaining = len(word) - j
        for size in range(1, remaining + 1):
            rate = DEATH * CONTINUE_DELETE ** (size - 1)
            if size < remaining or not clips:
                rate *= 1 - CONTINUE_DELETE
            moves[word[:j] + word[j + size:]] += rate
    return moves


def weighted_powers(source, target, max_length, clips, retain):
    """Coefficients of the matrix series with the uniformization exponential removed."""
    uniform_rate = total(max_length)
    distribution = {source: F(1)}
    coefficients = [F(source == target)]
    for step in range(1, STEPS + 1):
        updated = Counter()
        for word, mass in distribution.items():
            row = rates(word, max_length, clips)
            kept = {after: rate for after, rate in row.items() if retain(after)}
            self_loop = uniform_rate - total(len(word))
            assert 0 <= self_loop + sum(kept.values()) <= uniform_rate
            updated[word] += mass * self_loop
            for after, rate in kept.items():
                updated[after] += mass * rate
        distribution = updated
        assert sum(distribution.values()) <= uniform_rate**step
        coefficients.append(F(distribution[target], factorial(step)))
    return coefficients


def convolution(a, b):
    return [sum(a[i] * b[n - i] for i in range(n + 1)) for n in range(STEPS + 1)]


def gaps(word, anchors):
    if any(anchor not in word for anchor in anchors):
        return None
    positions = [-1] + [word.index(anchor) for anchor in anchors] + [len(word)]
    return [word[left + 1:right] for left, right in zip(positions, positions[1:])]


def compare(source, target, anchors, cap):
    start_gaps = gaps(source, anchors)
    target_gaps = gaps(target, anchors)
    full_cap = len(anchors) + (len(anchors) + 1) * cap

    def retained(word):
        blocks = gaps(word, anchors)
        return blocks is not None and all(len(block) <= cap for block in blocks)

    full = weighted_powers(source, target, full_cap, True, retained)
    value = [F(1)] + [F(0)] * STEPS
    for i, (parent, child) in enumerate(zip(start_gaps, target_gaps)):
        marks = (1,) * len(parent)
        leaf = weighted_powers(marks, child, cap, i == len(anchors), lambda word: len(word) <= cap)
        value = convolution(value, leaf)
    assert full == value


def verify():
    for cap in (1, 2, 3):
        compare((1,), (0,), (), cap)
        compare((1, 2), (1, 0, 0) if cap >= 2 else (1, 0), (1,), cap)
        compare((1, 2, 3), (0, 2, 0), (2,), cap)
        compare((1, 2, 3), (0, 1, 0, 3, 0), (1, 3), cap)

    assert rates((1,), 2, True)[()] == DEATH
    assert rates((1,), 2, False)[()] == DEATH * (1 - CONTINUE_DELETE)
    full_cap = 4
    paths = [weighted_powers((1, 2), (0,), full_cap, True, lambda word: len(word) <= cap)
             for cap in range(2, full_cap + 1)]
    assert all(all(a <= b for a, b in zip(left, right)) for left, right in zip(paths, paths[1:]))


if __name__ == "__main__":
    verify()
    print("Finite uniformization, geometric deletion tails and marked gap coefficients matched.")
