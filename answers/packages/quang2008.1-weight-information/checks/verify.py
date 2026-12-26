"""Check exact nuisance cancellation, finite calibration and criterion breakpoints."""

from fractions import Fraction as F
from itertools import combinations, product
from math import factorial, isqrt, log, prod

from pair_test import (
    compositions, exact_tail_probability, mismatch_probabilities, monte_carlo_tail_probability,
    multinomial_mass, normalize, recover_weights,
)


def conditional_law_check():
    profiles = [(F(1, 2), F(1, 3), F(1, 6)), (F(1, 4), F(1, 4), F(1, 2))]
    for weights, s in product([(F(4, 7), F(3, 7)), (F(0), F(1)), (F(1, 2), F(1, 2))],
                               [F(1, 3), F(2, 5), F(1, 50)]):
        # s is the path survival after averaging rates.
        def joint(a, b):
            return sum(w * p[a] * (s * int(a == b) + (1 - s) * p[b])
                       for p, w in zip(profiles, weights))
        assert sum(joint(a, b) for a, b in product(range(3), repeat=2)) == 1
        pairs = tuple(combinations(range(3), 2))
        raw = tuple(joint(a, b) for a, b in pairs)
        rho = tuple(joint(a, b) + joint(b, a) for a, b in pairs)
        assert normalize(rho) == mismatch_probabilities(profiles, weights)
        assert recover_weights(profiles, raw) == recover_weights(profiles, normalize(rho)) == weights
        merged = mismatch_probabilities([profiles[0], profiles[0], profiles[1]],
                                       [weights[0] / 2, weights[0] / 2, weights[1]])
        assert merged == normalize(rho)


def exact_calibration_check():
    null = (F(3, 7), F(2, 7), F(2, 7))
    enumerated = 0
    for n in range(8):
        scores = [(exact_tail_probability(counts, null), multinomial_mass(counts, null))
                  for counts in compositions(n, len(null))]
        assert sum(probability for _, probability in scores) == 1
        for level, _ in scores:
            assert sum(probability for p, probability in scores if p <= level) <= level
        enumerated += len(scores)
    assert monte_carlo_tail_probability((0, 0, 0), null, 100, 11) == 1
    assert monte_carlo_tail_probability((1, 1, 3), null, 100, 11) >= F(1, 101)
    return enumerated


def odd_chi_square_tail_upper(d):
    # erfc(sqrt(d)) <= exp(-d)/sqrt(pi*d);
    # gamma recurrence from shape 1/2 and elementary e, sqrt(pi) lower bounds.
    recurrence = F(1) + sum(F(2 ** (j + 1) * d ** (j + 1), prod(range(1, 2*j + 2, 2)))
                            for j in range((d - 3) // 2 + 1))
    assert sum(F(1, factorial(i)) for i in range(8)) > F(2718, 1000)
    return F(1000, 2718) ** d * recurrence / (F(17, 10) * isqrt(d))


def penalty_check():
    to_verify = {10: 26, 20: 43, 30: 59, 40: 75, 50: 91, 60: 106}
    for k, boundary in to_verify.items():
        d = k - 1
        n = boundary - 1
        assert (1 - k / n) * log(n) < 2 < (1 - k / boundary) * log(boundary)
        cutoff_tail = (odd_chi_square_tail_upper(d) if d in (9, 19)
                       else (2 / 2.718) ** (d / 2))
        assert cutoff_tail < F(1, 20)
        for p in (0, 1, 17, 61):
            n = p + d + 100
            diff = F(2 * (p + d) * n, n - p - d - 1) - F(2 * p * n, n - p - 1)
            assert diff == F(2 * d * n * (n - 1), (n - p - 1) * (n - p - d - 1))


if __name__ == "__main__":
    conditional_law_check()
    penalty_check()
    print(f"Checked two-taxon cancellation and rank recovery, six penalty breakpoints, and {exact_calibration_check()} null count outcomes.")
