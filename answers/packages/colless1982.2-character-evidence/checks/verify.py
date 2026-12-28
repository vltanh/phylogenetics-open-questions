"""Compare the reduced algorithm with explicit spin and block enumeration."""

from fractions import Fraction as F
from itertools import product
from math import comb

from character_evidence import (
    candidate_ratios,
    compare_with_complex_character,
    likelihood_interval,
    quartet_probabilities,
)


def from_edge_flips(r, s):
    mass = {}
    rates = [r, r, r, r, s]
    for root in (0, 1):
        for flip in product((0, 1), repeat=5):
            probability = F(1, 2)
            for e, theta in enumerate(rates):
                probability *= (1 - theta if flip[e] else 1 + theta) / 2
            pattern = tuple(root ^ flip[j] ^ (flip[4] if j >= 2 else 0) for j in range(4))
            mass[pattern] = mass.get(pattern, F(0)) + probability
    assert sum(mass.values()) == 1
    return mass[(0, 0, 1, 1)], mass[(0, 1, 0, 1)]


def partitions(n, smallest=1):
    if n == 0:
        yield ()
    for size in range(smallest, n + 1):
        for rest in partitions(n - size, size):
            yield (size,) + rest


def exhaustive_points(m):
    return {(len(sizes), F(sum(comb(size, 2) for size in sizes), comb(m, 2)))
            for sizes in partitions(m)}


def check_quartet():
    for r, s in product((F(1, 5), F(1, 2), F(3, 4), F(7, 8)), repeat=2):
        assert quartet_probabilities(r, s) == from_edge_flips(r, s)


def check_profiles():
    a, b = quartet_probabilities(F(1, 2), F(1, 2))
    for m in range(2, 11):
        profiles = exhaustive_points(m)
        known = {z for _, z in profiles} | {F(i, 10) for i in range(11)}
        for c in known:
            expected = tuple(candidate_ratios(profiles, a, b, c, m))
            assert likelihood_interval(m, a, b, c) == (min(expected), max(expected))


def check_six_characters():
    a, b = quartet_probabilities(F(1, 2), F(1, 2))
    aa, bb = quartet_probabilities(F(3, 4), F(3, 4))
    opposing = aa / bb
    assert (a, b, opposing) == (F(17, 256), F(9, 256), F(193, 49))
    low_example = (a + 4 * a**6) / (b + 4 * b**6)
    high_example = (a / b) ** 3
    assert low_example < opposing < high_example
    ambiguous = likelihood_interval(6, a, b, F(1, 5))
    assert ambiguous[0] <= low_example < high_example <= ambiguous[1]
    assert compare_with_complex_character(ambiguous, opposing) == "no strict common choice"
    robust = likelihood_interval(6, a, b, F(1, 2))
    assert robust[1] == (3 * a**2 + 5 * a**3) / (3 * b**2 + 5 * b**3)
    assert compare_with_complex_character(robust, opposing) == "robust B"
    print(f"At correlation 1/5, examples give {float(low_example):.6f} and {float(high_example):.6f}.")
    print(f"At correlation 1/2, the maximum is {float(robust[1]):.6f} < {float(opposing):.6f}.")


if __name__ == "__main__":
    check_quartet()
    check_profiles()
    check_six_characters()
    print("Exact checks passed.")
