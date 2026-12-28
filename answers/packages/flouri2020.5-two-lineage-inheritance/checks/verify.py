"""Independent exact-rational regression checks of the executable interface."""

from fractions import Fraction as F
from math import comb

from likelihood_wrapper import (
    evaluate_locus,
    history_weights,
    pulse_likelihood,
    quadrature,
    recover_moments,
)


def moment(law, k):
    return sum(w * p**k for p, w in law)


def average(law, f):
    return sum(w * f(p) for p, w in law)


def main():
    for denominator in range(1, 13):
        for numerator in range(denominator + 1):
            m = F(numerator, denominator)
            for t in (F(0), F(1, 4), F(1, 2), F(3, 4), F(1)):
                s = m * m + t * (m - m * m)
                for interior in (False, True):
                    if interior and not (0 < m < 1 and s < m):
                        continue
                    law = quadrature(m, s, strictly_interior=interior)
                    assert len(law) <= 2
                    assert all(0 <= x <= 1 and 0 < w <= 1 for x, w in law)
                    if interior:
                        assert all(0 < x < 1 for x, _ in law)
                    assert [moment(law, k) for k in range(3)] == [F(1), m, s]
                    for c in (F(0), F(2, 5), F(1)):
                        for p in (F(0), F(1, 3), F(1)):
                            weights = history_weights(c, p)
                            assert sum(weights) == 1 and min(weights) >= 0
                        # Basis observations separately exercise all six routes.
                        for h in range(6):
                            K = tuple(F(j == h) for j in range(6))
                            calls = []

                            def evaluator(p, c=c, K=K, calls=calls):
                                calls.append(p)
                                return pulse_likelihood(c, K, p)

                            value = evaluate_locus(
                                m, s, evaluator, strictly_interior=interior
                            )
                            expected = (
                                c * m,
                                c * (1 - m),
                                (1 - c) * s,
                                (1 - c) * (m - s),
                                (1 - c) * (m - s),
                                (1 - c) * (1 - 2 * m + s),
                            )[h]
                            assert value == expected and len(calls) <= 2
                    c, a, b = F(1, 5), F(2, 3), F(1, 4)
                    cross = a * m
                    within = c + (1 - c) * (a * s + b * (1 - 2 * m + s))
                    assert recover_moments(cross, within, c, a, b) == (m, s)
                    at_mean = c + (1 - c) * (a * m * m + b * (1 - m) ** 2)
                    assert within - at_mean == (1 - c) * (a + b) * (s - m * m)
    A = ((F(1, 4), F(1, 2)), (F(3, 4), F(1, 2)))
    B = ((F(1, 8), F(4, 13)), (F(2, 3), F(9, 13)))
    assert [moment(A, k) for k in range(3)] == [moment(B, k) for k in range(3)]
    assert moment(A, 3) == F(7, 32) and moment(B, 3) == F(79, 384)
    for n in range(9):
        counts = [
            average(A, lambda p, n=n, k=k: comb(n, k) * p**k * (1 - p) ** (n - k))
            for k in range(n + 1)
        ]
        assert min(counts) >= 0 and sum(counts) == 1
    for c in (F(0), F(1, 5), F(1)):
        for h in range(6):
            K = tuple(F(j == h) for j in range(6))
            assert average(A, lambda p, c=c, K=K: pulse_likelihood(c, K, p)) == average(
                B, lambda p, c=c, K=K: pulse_likelihood(c, K, p)
            )
    for m, s in ((F(-1), F(0)), (F(1, 2), F(1, 8)), (F(1, 2), F(3, 4))):
        try:
            quadrature(m, s)
        except ValueError:
            pass
        else:
            raise AssertionError("Invalid moments were accepted")
    print("Quadrature, normalization, moment inversion and variance checks passed.")


if __name__ == "__main__":
    main()
