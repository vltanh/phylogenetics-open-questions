"""Exact arithmetic for calibrated finite-cohort concordance occupancy priors."""

from collections import Counter
from fractions import Fraction
from math import factorial, prod


def agreeing_pairs(size):
    return size * (size - 1) // 2


def block_weight(a, gamma, size):
    return prod(a + j for j in range(size)) * gamma**agreeing_pairs(size)


def coefficient_table(n, max_blocks, a, gamma, cap):
    """Count ordered positive block sizes, including the multinomial factors."""
    a, gamma = Fraction(a), Fraction(gamma)
    if not 0 <= cap <= n or not 0 <= max_blocks <= n or a <= 0 or not 0 < gamma <= 1:
        raise ValueError("invalid cohort, cap or prior parameters")
    by_size = [Fraction(0)] + [block_weight(a, gamma, s) / factorial(s) for s in range(1, cap+1)]
    table = [[Fraction(0)] * (n+1) for _ in range(max_blocks+1)]
    table[0][0] = Fraction(1)
    for k in range(1, max_blocks+1):
        for total in range(k, n+1):
            table[k][total] = sum(by_size[s] * table[k-1][total-s]
                                  for s in range(1, min(cap, total-k+1)+1))
    return table


def calibration(n, topologies, a, gamma, keep_largest=False):
    """Ratio of original to tilted normalizer, by occupied count or count/max."""
    max_blocks = min(n, topologies)
    if not keep_largest:
        original = coefficient_table(n, max_blocks, a, 1, n)
        balanced = coefficient_table(n, max_blocks, a, gamma, n)
        return {(k,): original[k][n] / balanced[k][n] for k in range(1, max_blocks+1)}
    ratios = {}
    original_previous = balanced_previous = [Fraction(0)] * (max_blocks+1)
    for cap in range(1, n+1):
        original = [row[n] for row in coefficient_table(n, max_blocks, a, 1, cap)]
        balanced = [row[n] for row in coefficient_table(n, max_blocks, a, gamma, cap)]
        for k in range(1, max_blocks+1):
            old = original[k] - original_previous[k]
            new = balanced[k] - balanced_previous[k]
            if new:
                ratios[k, cap] = old / new
        original_previous, balanced_previous = original, balanced
    return ratios


def block_key(counts, keep_largest):
    return (len(counts), max(counts)) if keep_largest else (len(counts),)


def conditional_weights(other_labels, likelihoods, a, gamma, ratios, keep_largest=False):
    """Unnormalized full conditional given the other assignments and a locus's scores."""
    a, gamma = Fraction(a), Fraction(gamma)
    counts = Counter(other_labels)
    largest = max(counts.values(), default=0)
    result = {}
    for label, score in likelihoods.items():
        size = counts[label]
        occupied = len(counts) + (size == 0)
        key = (occupied, max(largest, size+1)) if keep_largest else (occupied,)
        result[label] = Fraction(score) * (a+size) * gamma**size * ratios[key]
    return result
