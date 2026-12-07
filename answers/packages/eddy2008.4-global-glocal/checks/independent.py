"""Exact path enumeration and finite score distributions on abstract letters."""

from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from math import comb, prod

from verify import FORWARD, P, Q, R, VITERBI, factors, window_odds


def path_emissions(n, length):
    """Enumerate each prefix, complete query route and suffix."""
    p = F(length, length+2)
    core_length = 2*n+1
    flank_length = length-core_length
    for prefix in range(flank_length+1):
        for branch in product((P, Q), repeat=n):
            emissions = [R]*prefix + [R]
            for match in branch:
                emissions.extend((match, R))
            emissions.extend([R]*(flank_length-prefix))
            yield (1-p)**2 * p**flank_length / 2**n, emissions


def group_by_profile(word, n):
    return tuple(weight*prod(emission[letter] for emission, letter in zip(emissions, word))
                 for weight, emissions in path_emissions(n, len(word)))


def check_path_formulas():
    for n, length in ((0, 1), (0, 4), (1, 3), (1, 5), (2, 5), (2, 6)):
        m, gamma, null_length = factors(length, n)
        rows = tuple(path_emissions(n, length))
        unconditional_length_mass = sum(weight for weight, _ in rows)
        assert unconditional_length_mass / null_length == m*gamma
        for word in product(range(3), repeat=length):
            paths = group_by_profile(word, n)
            null_letters = prod(R[a] for a in word)
            for best, value in ((False, sum(paths)), (True, max(paths))):
                assert window_odds(word, n, best) == (
                    value/(null_letters*null_length),
                    value/(null_letters*unconditional_length_mass),
                )
            forward_raw, forward = window_odds(word, n, False)
            viterbi_raw, viterbi = window_odds(word, n, True)
            assert 0 < viterbi <= forward
            assert 0 < viterbi_raw <= forward_raw
            peak = max(prod(FORWARD[word[i+2*j+1]] for j in range(n)) for i in range(m))
            assert peak/m <= forward <= peak


def trinomial_mass(odds, n):
    distribution = defaultdict(F)
    for a in range(n+1):
        for b in range(n-a+1):
            c = n-a-b
            k = comb(n, a)*comb(n-a, b)
            score = odds[0]**a * odds[1]**b * odds[2]**c
            distribution[score] += k*R[0]**a*R[1]**b*R[2]**c
    return dict(distribution)


def check_global_laws():
    for odds, tilt_mass in ((FORWARD, F(1)), (VITERBI, F(7, 8))):
        distribution = {F(1): F(1)}
        for n in range(1, 9):
            recurrence = defaultdict(F)
            for score, weight in distribution.items():
                for coordinate, letter_weight in zip(odds, R):
                    recurrence[score*coordinate] += weight*letter_weight
            distribution = trinomial_mass(odds, n)
            assert recurrence == distribution
            assert sum(distribution.values()) == 1
            assert sum(score*weight for score, weight in distribution.items()) == tilt_mass**n
            assert max(distribution) == odds[0]**n
            assert distribution[max(distribution)] == F(1, 8)**n


if __name__ == "__main__":
    check_path_formulas()
    check_global_laws()
    print("Exact enumeration agrees with the path, scan and trinomial score laws")
