"""Exact rational quadrature for the explicitly modeled two-lineage pulse.

The fixed-p evaluator must supply the paper's p-independent conditional
observation mechanism. See msci.py for an evaluator using DNA sequences.
"""

from fractions import Fraction as F


def quadrature(mean, second, *, strictly_interior=False):
    """Return (node, weight) pairs matching moments 0, 1 and 2 exactly.

    Inputs are rational numbers. Use strictly_interior=True when the evaluator
    cannot accept endpoint networks. It requires either an interior singleton
    or strict inequalities mean**2 < second < mean.
    """
    m, s = F(mean), F(second)
    if not (0 <= m <= 1 and m * m <= s <= m):
        raise ValueError(
            "Moments must satisfy 0 <= mean <= 1 and mean² <= second <= mean"
        )
    if s == m * m:
        if strictly_interior and not 0 < m < 1:
            raise ValueError(
                "An endpoint singleton has no strictly interior representative"
            )
        return ((m, F(1)),)
    if strictly_interior:
        if not s < m:
            raise ValueError("Strictly interior quadrature requires second < mean")
        lo = (m - s) / (2 * (1 - m))
        hi = m + (s - m * m) / (m - lo)
        w = (m - lo) / (hi - lo)
        return ((lo, 1 - w), (hi, w))
    x, w = s / m, m * m / s
    return ((F(0), 1 - w), (x, w))


def evaluate_locus(mean, second, fixed_p_likelihood, *, strictly_interior=False):
    """Evaluate a compatible locus likelihood using at most two oracle calls."""
    return sum(
        weight * fixed_p_likelihood(node)
        for node, weight in quadrature(
            mean, second, strictly_interior=strictly_interior
        )
    )


def history_weights(c, p):
    """Return merged-left, merged-right, LL, LR, RL and RR weights, in order."""
    return (
        c * p,
        c * (1 - p),
        (1 - c) * p * p,
        (1 - c) * p * (1 - p),
        (1 - c) * (1 - p) * p,
        (1 - c) * (1 - p) * (1 - p),
    )


def pulse_likelihood(c, conditional_likelihoods, p):
    if len(conditional_likelihoods) != 6:
        raise ValueError("The six complete routing histories each need a likelihood")
    return sum(w * k for w, k in zip(history_weights(c, p), conditional_likelihoods))


def recover_moments(cross, within, c, a, b):
    """Known-demography inversion of the two coalescence-event probabilities."""
    cross, within, c, a, b = map(F, (cross, within, c, a, b))
    if not (c < 1 and a > 0 and b >= 0):
        raise ValueError("Moment recovery requires c < 1, a > 0 and b >= 0")
    m = cross / a
    s = ((within - c) / (1 - c) - b + 2 * b * m) / (a + b)
    return m, s
