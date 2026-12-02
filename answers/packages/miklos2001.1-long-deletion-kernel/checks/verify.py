"""Exact Taylor-coefficient checks for the labelled gap factorization."""

from collections import defaultdict
from fractions import Fraction
from itertools import combinations
from math import factorial


BIRTH_RATE = Fraction(3, 16)
BIRTH_STOP = Fraction(3, 4)
DELETIONS = (Fraction(1, 5), Fraction(2, 5), Fraction(1, 7))
DEATH_RATE = sum(DELETIONS)
ORDER = 3


def events(word, zeros, overflow):
    """Enumerate all births that could be retained and all deletion proposals."""
    for start in range(len(word) + 1):
        for size in range(1, overflow + 1):
            rate = BIRTH_RATE * BIRTH_STOP * (1 - BIRTH_STOP) ** (size - 1)
            yield word[:start] + zeros * size + word[start:], rate, False
    for start in range(len(word)):
        for size, rate in enumerate(DELETIONS, 1):
            yield word[:start] + word[start + size :], rate, start + size > len(word)


def coefficients(start, finish, allowed, kills_overrun, birth_limit):
    """Retain all outgoing rates on the diagonal of the killed generator."""
    distribution = {start: Fraction(1)}
    result = [Fraction(start == finish)]
    for order in range(1, ORDER + 1):
        updated = defaultdict(Fraction)
        for word, weight in distribution.items():
            depart = BIRTH_RATE * (len(word) + 1) + DEATH_RATE * len(word)
            updated[word] -= weight * depart
            for candidate, rate, overrun in events(word, (0,), birth_limit):
                if allowed(candidate) and not (overrun and kills_overrun):
                    updated[candidate] += weight * rate
        distribution = {word: value for word, value in updated.items() if value}
        result.append(distribution.get(finish, Fraction(0)) / factorial(order))
    return result


def multiply(left, right):
    return [
        sum(left[k] * right[j - k] for k in range(j + 1))
        for j in range(ORDER + 1)
    ]


def gaps(word, anchors):
    """Length of each gap, or None if a required ancestor has died."""
    positions = [-1]
    for anchor in anchors:
        if anchor not in word:
            return None
        positions.append(word.index(anchor))
    positions.append(len(word))
    return tuple(right - left - 1 for left, right in zip(positions, positions[1:]))


def compare(initial, final, anchors, cutoff):
    parent_gaps = gaps(initial, anchors)
    child_gaps = gaps(final, anchors)
    if max(parent_gaps + child_gaps) > cutoff:
        return False

    def allowed(candidate):
        lengths = gaps(candidate, anchors)
        return lengths is not None and max(lengths) <= cutoff

    direct = coefficients(initial, final, allowed, False, cutoff)
    anchored = [
        (-DEATH_RATE * len(anchors)) ** k / factorial(k)
        for k in range(ORDER + 1)
    ]
    for index, (p, q) in enumerate(zip(parent_gaps, child_gaps)):
        gap = coefficients(
            (1,) * p,
            (0,) * q,
            lambda word: len(word) <= cutoff,
            index < len(anchors),
            cutoff,
        )
        anchored = multiply(anchored, gap)
    assert direct == anchored, (initial, final, anchors, cutoff, direct, anchored)
    return True


def main():
    cases = 0
    for n in range(4):
        initial = tuple(range(1, n + 1))
        for m in range(4):
            for retained in range(min(n, m) + 1):
                for anchors in combinations(initial, retained):
                    for indices in combinations(range(m), retained):
                        final = [0] * m
                        for index, anchor in zip(indices, anchors):
                            final[index] = anchor
                        for k in (2, 3):
                            cases += compare(initial, tuple(final), anchors, k)
    zero = (0,)
    terminal = coefficients((1,), (), lambda word: len(word) <= 2, False, 2)
    anchored = coefficients((1,), (), lambda word: len(word) <= 2, True, 2)
    assert terminal[1] == DEATH_RATE
    assert anchored[1] == DELETIONS[0]
    assert coefficients((), zero, lambda word: len(word) <= 2, True, 2)[1] == (
        BIRTH_RATE * BIRTH_STOP
    )
    print(f"Checked {cases} finite homology cases through Taylor order {ORDER}.")
    print("Verified terminal clipping and protected-anchor rates exactly.")


if __name__ == "__main__":
    main()
