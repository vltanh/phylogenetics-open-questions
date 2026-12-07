"""Importance sampling for ranked clock times in independent beta coordinates."""

import argparse
from fractions import Fraction
import itertools
import json
import math
import random
import statistics


def prior_shapes(dimension):
    return [(j, 1) for j in range(1, dimension + 1)]


def ordered_coordinates(ratios):
    coordinates = list(ratios)
    for j in range(len(coordinates) - 2, -1, -1):
        coordinates[j] *= coordinates[j + 1]
    return coordinates


def tilt_shapes(exponents):
    return [(j + total, 1) for j, total in enumerate(itertools.accumulate(exponents), 1)]


def tilt_moments(exponents):
    """Mean and relative variance of the unit-scale ordered monomial under the prior."""
    accumulated = tuple(itertools.accumulate(exponents))
    mean = math.prod(Fraction(j, j + a) for j, a in enumerate(accumulated, 1))
    second_moment = math.prod(Fraction(j, j + 2*a) for j, a in enumerate(accumulated, 1))
    return mean, second_moment / mean**2 - 1


class ProductBeta:
    def __init__(self, shapes):
        self.shapes = tuple(shapes)
        if any(not math.isfinite(a) or a <= 0 for pair in self.shapes for a in pair):
            raise ValueError("beta shapes must be positive")
        self.normalizers = tuple(math.lgamma(a + b) - math.lgamma(a) - math.lgamma(b)
                                 for a, b in self.shapes)

    def sample(self, rng):
        ratios = []
        for alpha, beta in self.shapes:
            for _ in range(64):
                value = rng.betavariate(alpha, beta)
                if 0.0 < value < 1.0:
                    ratios.append(value)
                    break
            else:
                raise ArithmeticError("beta sampling exhausted floating-point precision")
        return ratios

    def log_density(self, ratios):
        return sum(z + (a - 1) * math.log(value) + (b - 1) * math.log1p(-value)
                   for value, (a, b), z in zip(ratios, self.shapes, self.normalizers))


def log_sum_exp_pair(x, y):
    return max(x, y) + math.log1p(math.exp(-abs(x - y)))


def estimate(draw_parameters, quantile, log_likelihood, guide, defensive, draws, rng):
    """Return log evidence and an estimated relative variance per likelihood evaluation.

    draw_parameters samples the birth–death hyperprior, or returns a fixed parameter.
    quantile(parameters, u) is the conditional prior quantile from Eq. (15) or (17).
    The guide must be fitted on independent data before calling this function.
    """
    if not 0 < defensive <= 1 or draws < 2:
        raise ValueError("use at least two draws and a defensive fraction in (0, 1]")
    prior = ProductBeta(prior_shapes(len(guide.shapes)))
    log_weights = []
    for _ in range(draws):
        parameters = draw_parameters(rng)
        ratios = (prior if rng.random() < defensive else guide).sample(rng)
        times = [quantile(parameters, u) for u in ordered_coordinates(ratios)]
        log_l = log_likelihood(parameters, times)
        if defensive == 1:
            log_weights.append(log_l)
            continue
        log_p = prior.log_density(ratios)
        log_q = log_sum_exp_pair(math.log(defensive) + log_p,
                                math.log1p(-defensive) + guide.log_density(ratios))
        log_weights.append(log_l + log_p - log_q)
    offset = max(log_weights)
    if offset == -math.inf:
        return -math.inf, math.nan
    weights = [math.exp(x - offset) for x in log_weights]
    mean = statistics.fmean(weights)
    return offset + math.log(mean), statistics.variance(weights) / mean**2


def fit_guide(dimension, draw_parameters, quantile, log_likelihood, draws, rng):
    """Fit beta moments to a separate set of prior samples weighted by likelihood."""
    if draws < 2:
        raise ValueError("use at least two pilot draws")
    prior = ProductBeta(prior_shapes(dimension))
    samples = []
    for _ in range(draws):
        parameters = draw_parameters(rng)
        ratios = prior.sample(rng)
        times = [quantile(parameters, u) for u in ordered_coordinates(ratios)]
        samples.append((ratios, log_likelihood(parameters, times)))
    offset = max(score for _, score in samples)
    if offset == -math.inf:
        return prior
    weights = [math.exp(score - offset) for _, score in samples]
    total = sum(weights)
    fitted = []
    for j, (alpha, beta) in enumerate(prior.shapes):
        mean = sum(w * ratios[j] for (ratios, _), w in zip(samples, weights)) / total
        variance = sum(w * (ratios[j] - mean)**2
                       for (ratios, _), w in zip(samples, weights)) / total
        if variance <= 0 or variance >= mean * (1 - mean):
            fitted.append((alpha, beta))
            continue
        concentration = min(10_000, mean * (1 - mean) / variance - 1)
        fitted.append((max(0.1, mean * concentration), max(0.1, (1 - mean) * concentration)))
    return ProductBeta(fitted)


def yule_quantile(birth, u):
    return -math.log1p(u * math.expm1(-birth)) / birth


def opposite_cherry_loglikelihood(rate, cherry_ranks, sites, singleton=False):
    """Full binary pattern at each site, with opposite states in every tip cherry."""
    def likelihood(_, times):
        return sites * (
            sum(math.log(-math.expm1(-4 * rate * times[j])) - math.log(4)
                for j in cherry_ranks)
            - (math.log(2) if singleton else 0)
        )
    return likelihood


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sites", type=int, default=100)
    parser.add_argument("--draws", type=int, default=10000)
    parser.add_argument("--birth", type=float, default=1.0)
    parser.add_argument("--substitution", type=float, default=0.25)
    args = parser.parse_args()
    if min(args.sites, args.birth, args.substitution) <= 0:
        parser.error("sites, birth and substitution must be positive")
    rng = random.Random(8234)
    likelihood = opposite_cherry_loglikelihood(args.substitution, (0,), args.sites, singleton=True)
    guide = ProductBeta(tilt_shapes([args.sites]))
    results = {}
    for label, defensive in (("prior", 1.0), ("defensive_guide", 0.1)):
        log_estimate, relative_variance = estimate(lambda _: args.birth, yule_quantile,
                                                   likelihood, guide, defensive, args.draws, rng)
        results[label] = {"log_evidence": log_estimate, "relative_variance": relative_variance}
    if args.birth == 4 * args.substitution:
        results["exact"] = {
            "log_evidence": args.sites * math.log(-math.expm1(-args.birth) / 8) - math.log1p(args.sites),
            "prior_relative_variance": float(tilt_moments([args.sites])[1]),
        }
    print(json.dumps(results, indent=2))


if __name__ == "__main__":
    main()
