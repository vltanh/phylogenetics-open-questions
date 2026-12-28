"""Screen an abstract finite-model seed using exact rational log enclosures."""

from dataclasses import dataclass
from fractions import Fraction


Rows = tuple[tuple[Fraction, ...], ...]


@dataclass(frozen=True)
class SeedStatistics:
    unconstrained: Rows
    constrained: Rows
    event_masses: tuple[Fraction, ...]


def bounded_log_series(ratio: Fraction, terms: int) -> tuple[Fraction, Fraction]:
    z = (ratio - 1) / (ratio + 1)
    power = z
    z_squared = z * z
    subtotal = Fraction(0)
    for j in range(terms):
        subtotal += power / (2 * j + 1)
        power *= z_squared
    tail = power / ((2 * terms + 1) * (1 - z_squared))
    return 2 * subtotal, 2 * (subtotal + tail)


def log_enclosure(ratio: Fraction, terms: int = 24) -> tuple[Fraction, Fraction]:
    """Bound the natural logarithm from below and above."""
    ratio = Fraction(ratio)
    if ratio <= 0 or type(terms) is not int or terms < 1:
        raise ValueError("Expected a positive ratio and a positive series length")
    exponent = ratio.numerator.bit_length() - ratio.denominator.bit_length()
    mantissa = ratio / Fraction(2) ** exponent
    if mantissa < 1:
        exponent -= 1
        mantissa *= 2
    lo, hi = bounded_log_series(mantissa, terms)
    log_two_lo, log_two_hi = bounded_log_series(Fraction(2), terms)
    shifts = sorted((exponent * log_two_lo, exponent * log_two_hi))
    return lo + shifts[0], hi + shifts[1]


def screened_seed(base: Rows, statistics: SeedStatistics, eta: Fraction,
                  smoothing: tuple[Fraction, ...], terms: int = 24):
    """Return normalized rows and an enclosure of the gain certificate.

    Retain a candidate only when the lower endpoint is nonnegative.
    """
    eta = Fraction(eta)
    if type(terms) is not int or terms < 1:
        raise ValueError("Expected a positive series length")
    if not 0 <= eta <= 1:
        raise ValueError("Annotation weight must lie between zero and one")
    masses = tuple(Fraction(mass) for mass in statistics.event_masses)
    if not masses or any(not 0 < mass <= 1 for mass in masses):
        raise ValueError("Each cached event must have positive baseline posterior mass")
    if not base or not (len(base) == len(statistics.unconstrained)
                        == len(statistics.constrained) == len(smoothing)):
        raise ValueError("Expected compatible cached rows and smoothing weights")
    lower = upper = Fraction(0)
    candidate = []
    for old, plain, annotated, prior in zip(
        base, statistics.unconstrained, statistics.constrained, smoothing, strict=True
    ):
        prior = Fraction(prior)
        old = tuple(map(Fraction, old))
        plain = tuple(map(Fraction, plain))
        annotated = tuple(map(Fraction, annotated))
        if not old or len(old) != len(plain) or len(old) != len(annotated):
            raise ValueError("Cached counts must match the baseline row dimensions")
        if any(value <= 0 for value in old) or sum(old) != 1 or prior <= 0:
            raise ValueError("Baseline rows must be positive and normalized with positive smoothing")
        if any(value < 0 for value in (*plain, *annotated)):
            raise ValueError("Cached counts must be nonnegative")
        counts = tuple((1 - eta) * a + eta * b for a, b in zip(plain, annotated, strict=True))
        denom = sum(counts) + prior
        updated = tuple((count + prior * p) / denom for count, p in zip(counts, old, strict=True))
        candidate.append(updated)
        for count, q, p in zip(counts, updated, old, strict=True):
            if count:
                lo, hi = log_enclosure(q / p, terms)
                lower += count * lo
                upper += count * hi
    for mass in masses:
        raised = mass + eta * (1 - mass)
        for a, b in ((raised, mass), (1 - raised, 1 - mass)):
            if a:
                lo, hi = log_enclosure(a / b, terms)
                lower -= a * hi
                upper -= a * lo
    return tuple(candidate), (lower, upper)
