"""Check weighted projection, sparse support, and a near-zero likelihood solver case."""

from fractions import Fraction as Q
from math import isclose, isinf, log
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'src'))
from penalties import (entropy_centroid, fit_moment_mixture, jc_pair,
                       olsen_projection, posterior_rows, relative_entropy)


def check_projection():
    rows = ((Q(2), Q(0)), (Q(0), Q(3)), (Q(0), Q(0)))
    weights = (Q(1, 2), Q(1, 3), Q(1, 6))
    profile, residual = olsen_projection(rows, weights)
    assert profile == (Q(2, 5), Q(3, 5)) and residual == Q(12, 5)
    assert olsen_projection(rows)[0] != profile
    for candidate in ((Q(1), Q(0)), (Q(0), Q(1)), (Q(1, 3), Q(2, 3))):
        q = candidate[0]
        loss = 4 * (1 - q) ** 2 + 6 * q ** 2
        assert loss == residual + 5 * sum((a - b) ** 2 for a, b in zip(profile, candidate))


def check_support_and_posterior():
    rows = ((1, 0, 0), (0, 1, 0))
    mass = (.3, .7)
    center, value = entropy_centroid(rows, mass)
    assert center == (.3, .7, 0.)
    assert isclose(value, -.3 * log(.3) - .7 * log(.7))
    assert isinf(relative_entropy(center, (1., 0., 0.)))
    pair = tuple(tuple(jc_pair(r, same) for r in (Q(2, 3), Q(1, 4)))
                 for same in (True, False))
    prior = (Q(2, 5), Q(3, 5))
    posterior = posterior_rows(pair, prior)
    probabilities = tuple(sum(a*b for a, b in zip(row, prior)) for row in pair)
    assert 4 * probabilities[0] + 12 * probabilities[1] == 1
    for k, weight in enumerate(prior):
        expected = 4 * probabilities[0] * posterior[0][k] + 12 * probabilities[1] * posterior[1][k]
        assert isclose(expected, weight, abs_tol=1e-15)


def check_endpoint_precision():
    eps = 1e-50
    rows = ((1., eps), (.1, 1.))
    frequencies = (.1, .9)
    target = (.5, .5)
    optimum = (.1 * (1 - eps) - .81 * eps) / (.9 * (1 - eps))
    weights, score, gap = fit_moment_mixture(rows, frequencies, (1., 2.), target, 0., 0,
                                             tolerance=1e-10)
    assert abs(weights[0] - optimum) < 1e-10 and gap < 1e-10
    exact = .1 * log(eps + (1 - eps) * optimum) + .9 * log(1 - .9 * optimum)
    assert isclose(score, exact, abs_tol=1e-14)


if __name__ == '__main__':
    check_projection()
    check_support_and_posterior()
    check_endpoint_precision()
    print('PASS: weighted exact projection, sparse entropy, posterior expectation, and analytic endpoint regression')
