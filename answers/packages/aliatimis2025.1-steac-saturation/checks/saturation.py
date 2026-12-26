"""Pairwise clock-JC saturation probability and large-locus constant."""

from math import exp, gamma, pi, sqrt

from scipy.integrate import quad
from scipy.stats import binom


def pair_constant(coalescence, decay, height):
    """The leading constant when the pair MRCA is height + Exp(coalescence)."""
    alpha = coalescence / (2 * decay)
    sigma = sqrt(3) / 4
    gaussian_positive_moment = sigma**alpha * 2**(alpha/2 - 1) * gamma((alpha+1)/2) / sqrt(pi)
    maximum_gap = .75 * exp(-2 * decay * height)
    return gaussian_positive_moment / maximum_gap**alpha


def pair_overflow(sites, coalescence, decay, height):
    """Evaluate the exact binomial mixture integral by numerical quadrature."""
    if sites < 1 or coalescence <= 0 or decay <= 0 or height < 0:
        raise ValueError("positive sample size and rates and nonnegative height required")
    alpha = coalescence / (2 * decay)
    maximum_gap = .75 * exp(-2 * decay * height)
    threshold = (3 * sites + 3) // 4
    limit = sqrt(sites) * maximum_gap
    # The integrand is supported on [0, limit]. Use short panels so integration
    # resolves the tail mass near the origin even for long loci.
    upper_transition = min(limit, max(1., sqrt(alpha) + 12.))
    def tail(y):
        return binom.sf(threshold-1, sites, max(0., .75-y/sqrt(sites)))

    near = quad(tail, 0., upper_transition, weight='alg', wvar=(alpha-1, 0),
                epsabs=1e-12)[0]
    far = 0.
    if upper_transition < limit:
        far = quad(lambda y: y**(alpha-1) * tail(y), upper_transition, limit,
                   epsabs=1e-12)[0]
    return alpha * (near + far) / limit**alpha
