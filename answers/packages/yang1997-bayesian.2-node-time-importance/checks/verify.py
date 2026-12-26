"""Check the transform, explicit likelihood families and the importance estimator."""

from fractions import Fraction
from itertools import product
import math
import random

from importance import ProductBeta, estimate, fit_guide, opposite_cherry_loglikelihood
from importance import ordered_coordinates, tilt_moments, tilt_shapes, yule_quantile


def transition(x, y, duration, rate):
    return 0.5 + (0.5 if x == y else -0.5) * math.exp(-2 * rate * duration)


def enumerate_likelihood(leaf_states, ages, edges, rate):
    k = len(leaf_states)
    result = 0.0
    for internal in product((0, 1), repeat=len(ages) - k):
        labels = leaf_states + internal
        result += 0.5 * math.prod(transition(labels[u], labels[v], ages[u] - ages[v], rate)
                                  for u, v in edges)
    return result


def check_clock_likelihoods():
    checked = 0
    for a in (0.07, 0.15, 0.33, 0.56, 0.75):
        for b in (0.42, 0.68, 0.91):
            if a >= b:
                continue
            for rate in (0.1, 0.25, 0.7, 1.5):
                p3 = enumerate_likelihood((0, 1, 0), (0, 0, 0, a, 1),
                                          ((4, 3), (4, 2), (3, 0), (3, 1)), rate)
                p4 = enumerate_likelihood((0, 1, 1, 0), (0, 0, 0, 0, a, b, 1),
                                          ((6, 4), (6, 5), (4, 0), (4, 1), (5, 2), (5, 3)), rate)
                l3 = opposite_cherry_loglikelihood(rate, (0,), 1, singleton=True)
                l4 = opposite_cherry_loglikelihood(rate, (0, 1), 1)
                assert math.isclose(p3, math.exp(l3(None, [a])), rel_tol=1e-12)
                assert math.isclose(p4, math.exp(l4(None, [a, b])), rel_tol=1e-12)
                checked += 2
    return checked


def verify():
    checked = check_clock_likelihoods()
    for dimension in range(1, 6):
        for exponents in product(range(4), repeat=dimension):
            mean, variance = tilt_moments(exponents)
            assert mean == math.prod(Fraction(j, alpha)
                                     for j, (alpha, _) in enumerate(tilt_shapes(exponents), 1))
            assert (variance > 0) == any(exponents)
    assert tilt_moments([6]) == (Fraction(1, 7), Fraction(36, 13))
    assert ordered_coordinates([0.25, 0.5, 0.6]) == [0.075, 0.3, 0.6]

    rates = (1.0, 1.02)
    variance_values = []
    for rate in rates:
        # The ratio of the likelihood at rate/4 to the unit-exponent-scale guide
        # is between 1 and rate**N at all times, up to a constant.
        n = 8
        likelihood = opposite_cherry_loglikelihood(rate/4, (0,), n, singleton=True)
        def draw(_):
            return 1.0
        exact = math.fsum(
            math.exp(likelihood(1.0, [yule_quantile(1.0, (i + 0.5) / 50000)]))
            for i in range(50000)
        ) / 50000
        guide = ProductBeta(tilt_shapes([n]))
        prior_run = estimate(draw, yule_quantile, likelihood, guide, 1, 20000, random.Random(501))
        guided_run = estimate(draw, yule_quantile, likelihood, guide, 0.1, 20000, random.Random(501))
        assert math.isclose(math.exp(guided_run[0]), exact, rel_tol=0.012)
        assert guided_run[1] < 0.1 * prior_run[1]
        ratio = rate**n
        assert (ratio - 1)**2 / (4 * ratio) < (1 + float(tilt_moments([n])[1])) / ratio**2 - 1
        variance_values.append((round(prior_run[1], 3), round(guided_run[1], 3)))

    def birth_prior(rng):
        return 0.8 if rng.random() < 0.4 else 1.2
    def likelihood(birth, times):
        u = math.expm1(-birth * times[0]) / math.expm1(-birth)
        return 5 * math.log(u)
    rng = random.Random(625)
    fitted = fit_guide(1, birth_prior, yule_quantile, likelihood, 3000, rng)
    joint_estimate, _ = estimate(birth_prior, yule_quantile, likelihood, fitted, 0.15, 20000, rng)
    assert math.isclose(math.exp(joint_estimate), 1/6, rel_tol=0.02)
    print(f"Passed {checked} full-state CFN checks, 1,364 moment cases and a hierarchical estimate.")
    print(f"Prior and guided relative variance estimates at matched and perturbed rates: {variance_values}")


if __name__ == "__main__":
    verify()
