"""Independent finite-state and numerical prior checks on toy data."""

from collections import defaultdict
from decimal import Decimal, localcontext
from fractions import Fraction
from itertools import product
from math import comb, isclose, prod

from information import information, truncation_cap, truncated_mean


EDGES = ((0, 4), (1, 4), (2, 5), (3, 5), (4, 5))


def pattern_law(fidelities, branch):
    """Sum hidden states directly and differentiate each transition product."""
    masses = defaultdict(Fraction)
    derivatives = defaultdict(Fraction)
    for assignment in product(range(4), repeat=6):
        factors = []
        slope = Fraction()
        for index, ((a, b), f) in enumerate(zip(EDGES, fidelities)):
            diagonal = Fraction(assignment[a] == assignment[b])
            factors.append(Fraction(1, 4) + (diagonal - Fraction(1, 4)) * f)
            if index == branch:
                slope = -Fraction(4, 3) * f * (diagonal - Fraction(1, 4))
        tips = assignment[:4]
        masses[tips] += prod(factors) / 4
        derivatives[tips] += slope * prod(factors[:branch] + factors[branch + 1:]) / 4
    return masses, derivatives


def check_fisher():
    for v in (
        (Fraction(1, 2),) * 4 + (Fraction(1),),
        (Fraction(1, 3),) * 4 + (Fraction(1),),
        (Fraction(1, 3), Fraction(2, 5), Fraction(1, 2), Fraction(3, 4), Fraction(4, 5)),
    ):
        for selected in (1, 4):
            masses, derivatives = pattern_law(v, selected)
            assert sum(masses.values()) == 1
            assert sum(derivatives.values()) == 0
            expected = sum(derivatives[x] ** 2 / masses[x] for x in masses)
            assert information(EDGES, v, 4, selected) == expected


def mean_reference(scale, cap):
    with localcontext() as context:
        context.prec = 90
        s, b = Decimal(str(scale)), Decimal(str(cap))
        return float(s - b / ((b / s).exp() - 1))


def check_numerical_prior():
    for scale, cap in ((1, 1e-22), (1, 2e-3), (1e-4, 1e-3), (1e-3, 1)):
        assert isclose(truncated_mean(scale, cap), mean_reference(scale, cap), rel_tol=3e-13)
    close = Fraction(10 ** 30 - 1, 10 ** 30)
    assert float(close) == 1.0
    cap = truncation_cap(close)
    assert isclose(cap, 7.5e-31, rel_tol=2e-15)
    assert isclose(truncated_mean(1e-2, cap), cap / 2, rel_tol=2e-15)
    assert truncation_cap(Fraction(1, 10 ** 400)) > 600


def check_continuous_prior():
    """Integrate toy Bernoulli predictive laws using truncated moments."""
    with localcontext() as context:
        context.prec = 70
        p = Decimal("0.35")
        cap = Decimal("0.4")
        constant, gamma = Decimal("0.25"), Decimal(2) / 3
        slopes = (Decimal("0.3"), Decimal("-0.2"))
        weights = (Decimal("0.2"), Decimal("0.8"))
        for n in (1, 4, 12):
            moments = []
            for slope in slopes:
                end = p + slope * cap
                bound = slope ** 2 / min(p * (1 - p), end * (1 - end))
                scale = constant * Decimal(n) ** (-gamma) / bound.sqrt()
                atom = (-cap / scale).exp()
                sequence = [Decimal(1)]
                for k in range(1, n + 1):
                    sequence.append(k * scale * sequence[-1] - cap ** k * atom / (1 - atom))
                moments.append(sequence)
            expected = Decimal(0)
            for successes in range(n + 1):
                failures = n - successes
                null = p ** successes * (1 - p) ** failures
                predictive = []
                for slope, moment in zip(slopes, moments):
                    value = sum(
                        comb(successes, a) * comb(failures, b) *
                        p ** (successes - a) * (1 - p) ** (failures - b) *
                        slope ** a * (-slope) ** b * moment[a + b]
                        for a in range(successes + 1) for b in range(failures + 1)
                    )
                    predictive.append(value)
                mixture = sum(w * value for w, value in zip(weights, predictive))
                posterior_tv = sum(abs(w * value / mixture - w)
                                   for w, value in zip(weights, predictive)) / 2
                expected += comb(n, successes) * null * posterior_tv
            assert expected <= min(1, 3 * constant * Decimal(n) ** (Decimal("0.5") - gamma) / 2)


if __name__ == "__main__":
    check_fisher()
    check_numerical_prior()
    check_continuous_prior()
    print("PASS: direct Fisher sums, high-precision prior means and continuous toy predictive laws")
