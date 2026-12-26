#!/usr/bin/env python3
"""Independent exact synthetic checks of the finite critical inverse."""

from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from finite_inverse import recover_word


def compositions(total, width):
    if width == 1:
        yield (total,)
        return
    for first in range(total + 1):
        for rest in compositions(total - first, width - 1):
            yield (first,) + rest


def independent_coefficients(word, h, p, attenuation):
    """Build f_n by enumerating all possible family sizes given L=n."""
    length = len(word)
    q = h / (1 + h)
    probabilities = [q] + [q**(n - 1) / (1 + h)**2 for n in range(1, length + 1)]
    original_unreplaced = [Q(0)] + [attenuation * q**(n - 1) / (1 + h)
                                     for n in range(1, length + 1)]
    coefficients = []
    for n in range(1, length + 1):
        count = Q(0)
        for sizes in compositions(n, length):
            first = next(i for i, size in enumerate(sizes) if size)
            term = original_unreplaced[sizes[first]] * (word[first] - p)
            for i, size in enumerate(sizes):
                if i != first:
                    term *= probabilities[size]
            count += term
        coefficients.append(count)
    return coefficients


def check_centered_variance(p, word):
    s, r = Q(2, 3), Q(4, 5)
    # Use a synthetic family count law with mean one. The conditional second
    # moment proof requires only the marginal count mean and founder survival.
    # Each row gives (length, original survival, probability).
    law = [(0, 0, Q(1, 6)), (1, 1, Q(2, 3)), (2, 0, Q(1, 6))]
    observed = {0: Q(1)}
    for bit in word:
        family = {}
        for length, survives, structure in law:
            for marks in product((0, 1), repeat=length):
                probability = structure
                for i, digit in enumerate(marks):
                    param = p + r * (bit - p) if i == 0 and survives else p
                    probability *= param if digit else 1 - param
                value = sum(marks) - p * length
                family[value] = family.get(value, Q(0)) + probability
        joined = {}
        for a, x in observed.items():
            for b, y in family.items():
                joined[a + b] = joined.get(a + b, Q(0)) + x * y
        observed = joined
    mean = sum(y * prob for y, prob in observed.items())
    variance = sum((y - mean)**2 * prob for y, prob in observed.items())
    u = s * r
    d = [bit - p for bit in word]
    base = len(word) * p * (1 - p)
    assert mean == u * sum(d)
    signal = base + (1 - 2 * p) * mean - variance
    assert signal == u**2 * sum(x*x for x in d)
    assert base * u**2 + (1 - 2 * p) * mean * u == signal
    if p in (0, 1):
        if all(bit == p for bit in word):
            assert mean == signal == 0
        else:
            assert (1 - 2 * p) * mean > 0
            assert signal / ((1 - 2 * p) * mean) == u
    else:
        assert base > 0 and signal > 0


def check_covariance():
    # Independent daughter laws conditional on each ancestral count.
    ancestor = ((1, Q(1, 4)), (2, Q(1, 2)), (3, Q(1, 4)))
    joint = {}
    for state, prob in ancestor:
        left = ((state - 1, Q(1, 2)), (state + 1, Q(1, 2)))
        right = ((state, Q(3, 5)), (state - 1, Q(1, 5)), (state + 1, Q(1, 5)))
        for (a, u), (b, v) in product(left, right):
            joint[a, b] = joint.get((a, b), Q(0)) + prob*u*v
    lm = sum(a * w for (a, b), w in joint.items())
    rm = sum(b * w for (a, b), w in joint.items())
    parent_m = sum(a * w for a, w in ancestor)
    assert lm == rm == parent_m
    assert sum((a - lm)*(b - rm)*w for (a, b), w in joint.items()) == Q(1, 2)


def main():
    checked = 0
    for n in range(1, 7):
        for word in product((0, 1), repeat=n):
            for h, u in ((Q(1, 2), Q(1, 4)), (Q(1), Q(1, 4)), (Q(2), Q(1, 10))):
                # Each attenuation allows a positive refresh rate at this depth.
                for p in (Q(0), Q(2, 7), Q(1, 2), Q(1)):
                    f = independent_coefficients(word, h, p, u)
                    assert recover_word(h, u, p, f) == word
                    checked += 1
    for n in range(15):
        for a in (Q(1, 3), Q(1), Q(7, 5)):
            birth_change = Q((n + 1)**2 - n**2)
            death_change = Q((n - 1)**2 - n**2)
            assert a*n*birth_change + a*n*death_change == 2*a*n
    for p in (Q(0), Q(2, 5), Q(1, 2), Q(1)):
        for word in ((0, 1, 1, 0), (0, 0), (1, 1)):
            check_centered_variance(p, word)
    check_covariance()
    print(f"PASS: {checked} exact finite word inversions and independent length/count/covariance checks")


if __name__ == "__main__":
    main()
