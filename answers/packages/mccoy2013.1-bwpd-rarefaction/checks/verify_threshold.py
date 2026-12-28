"""Check the sharp exponent-one unbiasedness threshold by exact subset enumeration.

The expected score is calculated directly over actual subsets, independently of
the hypergeometric formula. This is a regression check; the unrestricted theorem
is proved in Rarefaction/BalanceOne.lean.
"""

from fractions import Fraction
from itertools import combinations


def verify() -> int:
    cases = 0
    for population_size in range(1, 11):
        population = tuple(range(population_size))
        for side_size in range(population_size // 2 + 1):
            side = frozenset(range(side_size))
            full_score = Fraction(2 * side_size, population_size)
            for sample_size in range(1, population_size + 1):
                scores = []
                for sample in combinations(population, sample_size):
                    count = len(side.intersection(sample))
                    scores.append(Fraction(2 * min(count, sample_size - count), sample_size))
                expected = sum(scores, Fraction(0)) / len(scores)
                unbiased = sample_size >= 2 * side_size
                assert (expected == full_score) == unbiased
                assert expected <= full_score
                if not unbiased:
                    assert expected < full_score
                cases += 1
    return cases


if __name__ == "__main__":
    print(f"PASS: {verify()} exact rarefaction threshold cases")
