"""Checks using quadrature, a strict population quartet and exact locus enumeration."""

from itertools import combinations, product
from math import comb, log

import numpy as np
from scipy.integrate import quad_vec
from scipy.linalg import expm

from logdet import bias_corrected_loci, normalized_logdet, propagate, root_frequencies


def jc(decay):
    return decay * (np.ones((4, 4)) / 4. - np.eye(4))


def reset(destination):
    return log(2) * (np.tile(destination, (4, 1)) - np.eye(4))


def check_general_epoch():
    rng = np.random.default_rng(4)
    composition = np.full(4, .25)
    root = root_frequencies(jc(.4), composition, .9)
    for _ in range(20):
        rates = rng.uniform(.01, 1.5, (4, 4))
        rates -= np.diag(rates.sum(axis=1))
        c, t = rng.uniform(.01, 2., 2)
        below, joint, step = propagate(composition, root, rates, c, t)

        def from_coalescence(s):
            down = expm(s * rates)
            at_coalescence = composition @ expm((t-s) * rates)
            return c * np.exp(-c*s) * (down.T @ np.diag(at_coalescence) @ down)

        benchmark = (
            np.exp(-c*t) * (step.T @ root @ step)
            + quad_vec(from_coalescence, 0., t)[0]
        )
        np.testing.assert_allclose(joint, benchmark, atol=3e-14)
        np.testing.assert_allclose(joint.sum(axis=1), below, atol=3e-14)
        assert min(np.linalg.eigvalsh(joint - step.T @ root @ step)) > -1.e-13
        assert np.linalg.det(joint) > np.linalg.det(step.T @ root @ step)


def check_quartet():
    uniform = np.full(4, .25)
    ancestral_generator = jc(.25)
    root = root_frequencies(ancestral_generator, uniform, 1.)
    duration = -2 * log(31/32)
    _, cherry, internal_step = propagate(uniform, root, ancestral_generator, 1., duration)
    p = (3/8, 1/8, 1/4, 1/4)
    q = (1/8, 3/8, 1/4, 1/4)
    transitions = [expm(reset(profile)) for profile in (p, q, p, q)]
    means, jc_dist, logdet = {}, {}, {}
    for a, b in combinations(range(4), 2):
        if a // 2 == b // 2:
            joint = transitions[a].T @ cherry @ transitions[b]
        else:
            joint = (internal_step @ transitions[a]).T @ root @ (internal_step @ transitions[b])
        means[a, b] = np.trace(joint)
        jc_dist[a, b] = -np.log1p(-4./3. * (1. - means[a, b]))
        logdet[a, b] = normalized_logdet(joint)
    expected = {(0, 1): 47/128, (2, 3): 47/128, (0, 2): 97/256,
                (1, 3): 97/256, (0, 3): 93/256, (1, 2): 93/256}
    for pair, value in expected.items():
        assert abs(means[pair] - value) < 1e-14
    match = [means[0, 1] + means[2, 3], means[0, 2] + means[1, 3], means[0, 3] + means[1, 2]]
    corrected = [jc_dist[0, 1]+jc_dist[2, 3], jc_dist[0, 2]+jc_dist[1, 3],
                 jc_dist[0, 3]+jc_dist[1, 2]]
    det = [logdet[0, 1] + logdet[2, 3], logdet[0, 2] + logdet[1, 3],
           logdet[0, 3] + logdet[1, 2]]
    assert np.argmax(match) == 1 and np.argmin(corrected) == 1 and np.argmin(det) == 0
    np.testing.assert_allclose(det[1], det[2], atol=1e-14)


def check_bias():
    first = np.full((2, 2), .04)
    first += np.diag((.48, .36))
    second = np.array(((.21, .25), (.13, .41)))
    p = .61
    target = normalized_logdet(p * first + (1-p) * second)
    corrected_biases = []
    for n in (8, 16, 32, 64, 128):
        expected = np.zeros(2)
        for k in range(n+1):
            weight = comb(n, k) * p**k * (1-p)**(n-k)
            loci = np.array([first] * k + [second] * (n-k))
            expected += weight * np.asarray(bias_corrected_loci(loci))
        plugin_bias, corrected_bias = np.abs(expected - target)
        assert corrected_bias < plugin_bias
        corrected_biases.append(corrected_bias)
    assert corrected_biases[-1] < corrected_biases[-2] / 3.8


if __name__ == "__main__":
    check_general_epoch()
    check_quartet()
    check_bias()
    print("20 general-epoch quadratures, one exact-probability quartet,")
    print("and 253 enumerated binary locus configurations passed.")
