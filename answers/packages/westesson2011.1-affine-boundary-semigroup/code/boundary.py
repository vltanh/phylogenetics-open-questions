"""Exact rational evaluation of the boundary-burst letter transducer."""

from fractions import Fraction
from math import comb


def prefix_pmf(q, survival, cutoff, phases=1):
    """Prefix coefficients through cutoff, for integer γ/(μq) = phases."""
    if not 0 < q < 1 or not 0 <= survival <= 1 or cutoff < 0 or phases < 1:
        raise ValueError("require 0 < q < 1, survival in [0, 1], cutoff >= 0 and phases >= 1")
    coefficients = [Fraction(int(k == 0)) for k in range(cutoff + 1)]
    for _ in range(phases):
        updated = []
        loop = Fraction(0)
        for source in coefficients:
            loop = q * loop + (1 - q) * source
            updated.append(survival * source + (1 - survival) * loop)
        coefficients = updated
    return coefficients


def kernel(ancestor, descendant, q, survival, equilibrium, substitution, phases=1):
    """Sum all prefix lengths and order-preserving residue survival patterns."""
    m = len(descendant)
    table = prefix_pmf(q, survival, m, phases)
    prefix_letters = 1
    for j, letter in enumerate(descendant, 1):
        prefix_letters *= equilibrium[letter]
        table[j] *= prefix_letters
    for a in ancestor:
        next_row = [(1 - survival) * table[0]]
        for j, b in enumerate(descendant, 1):
            next_row.append((1 - survival) * table[j] + survival * substitution[a][b] * table[j - 1])
        table = next_row
    return table[m]


def length_cdf(input_length, output_cutoff, q, survival, phases=1):
    """Exact total probability through output_cutoff over all output words."""
    prefix = prefix_pmf(q, survival, output_cutoff, phases)
    cumulative = []
    total = 0
    for value in prefix:
        total += value
        cumulative.append(total)
    return sum(
        comb(input_length, surviving) * survival**surviving * (1 - survival)**(input_length - surviving)
        * cumulative[output_cutoff - surviving]
        for surviving in range(min(input_length, output_cutoff) + 1)
    )


def unit_constant_coefficients(q, survival, exponent, cutoff):
    """Series of H(z)/H(0) for any rational exponent γ/(μq), via its ODE."""
    r = q * survival / (1 - q + q * survival)
    a = exponent * (q - r)
    coefficients = [Fraction(1)]
    for k in range(cutoff):
        numerator = (a + (q + r) * k) * coefficients[k]
        if k:
            numerator -= q * r * (k - 1) * coefficients[k - 1]
        coefficients.append(numerator / (k + 1))
    return coefficients
