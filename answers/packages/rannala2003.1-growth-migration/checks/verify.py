"""Verify point-process factors and compare synthetic posterior samplers."""

from dataclasses import replace
import json
import math
import random
from statistics import mean

from coalescent import (
    Join, Move, Parameters, Tree, draw_history, exp_clock, exponential_integral,
    iterate, log_density, prior_state, rate_gibbs, statistics,
)


def close(a, b, tolerance=2e-12):
    assert abs(a - b) < tolerance, (a, b)


def hazard_integral(slope, start, end):
    if slope == 0.:
        return end - start
    return (math.exp(slope * end) - math.exp(slope * start)) / slope


def factors_checks():
    tree = Tree(3, ((0, 1), (3, 2)), ((0, 1), (1, 0), (3, 2), (2, 3)))
    params = Parameters((.7, 1.1), (.4, -.3, .2, -.5, 0.),
                        (.7, 1.9, 1.2, .6, .8), (.8, .2, .13, .17))
    samples = (0, 0, 1, 2)
    path = (Move(.2, 2, 0), Join(.4, 0, 2), Move(.9, 3, 3), Join(1., 1, 4), Join(2., 3, 5))
    q = statistics(tree, samples, params, path)
    assert q is not None
    assert q.coal_counts == [1, 0, 0, 1, 1]
    assert q.migration_counts == [0, 1, 0, 1]
    for actual, expected in zip(q.migration_exposure, (1.6, .2, 2.3, .2)):
        close(actual, expected)
    a = lambda x, y: hazard_integral(.4, x, y)
    c = lambda x, y: hazard_integral(-.5, x, y)
    first = a(0., .2) + 3 * a(.2, .4) + a(.4, .7)
    third = c(0., .2) + 3 * c(.2, .3) + c(.3, 1.1)
    for actual, expected in zip(q.coal_exposure, (first, 0., 0., third, .2)):
        close(actual, expected)
    close(q.log_shape, .4 * .4 - .5 * .3)
    # Multiply labeled event rates and all survival terms directly.
    event_log = math.log(.2 * .7 * .17 * .6 * .8) + .4 * .4 - .5 * .3
    hazard = (.8 * 1.6 + .2 * .2 + .13 * 2.3 + .17 * .2
              + .7 * first + .6 * third + .8 * .2)
    close(log_density(q, params), event_log - hazard)
    assert statistics(tree, samples, replace(params, gaps=(1.2, 1.1)), path) is None

    # Compare rate update arguments exactly with the conditional Gamma parameters.
    calls = []
    class Recorder:
        def gammavariate(self, shape, scale):
            calls.append((shape, scale))
            return 1.
    rate_gibbs(params, [q, q], Recorder())
    for (shape, scale), count, exposure in zip(
        calls, q.coal_counts + q.migration_counts, q.coal_exposure + q.migration_exposure,
    ):
        close(shape, 2. + 2. * count)
        close(scale, 1. / (2. + 2. * exposure))
    return tree, log_density(q, params)


def clock_checks():
    for slope in (-.4, 0., .6):
        for threshold in (.002, .2, 1.5):
            rate = 1.35
            delay = exp_clock(rate, slope, threshold)
            close(rate * exponential_integral(slope, 0., delay), threshold)
    assert math.isinf(exp_clock(.3, -.8, 2.))
    # Exact binary population split with one sample per species and zero migration.
    tree = Tree(2, ((0, 1),), ())
    params = Parameters((.7,), (-.3, .2, 0.), (.1, 5., .8), ())
    q = statistics(tree, (0, 1), params, (Join(1.1, 0, 1),))
    close(log_density(q, params), math.log(.8) - .8 * .4)
    rng = random.Random(17)
    mean_wait = mean(draw_history(tree, (0, 1), params, rng)[0].time - .7 for _ in range(5000))
    assert abs(mean_wait - 1 / .8) < .08
    return mean_wait


def posterior_checks(tree):
    samples = ((0, 1, 2),)
    data = (((0, 0, 0),),)
    independent = []
    rng = random.Random(222)
    draws = 0
    while len(independent) < 1300:
        state = prior_state(tree, samples, data, rng)
        draws += 1
        # Any one specified nucleotide at any tip has probability exactly 1/4.
        if rng.random() < 4. * math.exp(sum(state[2])):
            independent.append(state[0])

    rng = random.Random(192)
    state = prior_state(tree, samples, data, rng)
    chain = []
    for i in range(16500):
        state = iterate(tree, samples, data, state, rng)
        if i >= 1500:
            chain.append(state[0])
    summary = {}
    for key, scalar in (("first_population_growth", lambda p: p.growth[0]),
                        ("first_migration_rate", lambda p: p.migration[0]),
                        ("root_inverse_size", lambda p: p.inverse_size[-1]),
                        ("mean_root_age", lambda p: tree.ages(p.gaps)[-1])):
        exact_sample = mean(map(scalar, independent))
        correlated_sample = mean(map(scalar, chain))
        assert abs(exact_sample - correlated_sample) < .16, (key, exact_sample, correlated_sample)
        summary[key] = {"independent_rejection": exact_sample, "chain": correlated_sample}

    two_samples = samples + ((0, 0, 1, 2),)
    two_data = data + (((0, 0, 1, 2), (2, 2, 2, 2)),)
    state = prior_state(tree, two_samples, two_data, rng)
    for _ in range(1000):
        state = iterate(tree, two_samples, two_data, state, rng)
    for group, history in zip(two_samples, state[1]):
        assert math.isfinite(log_density(statistics(tree, group, state[0], history), state[0]))
    other_shape = Tree(4, ((2, 3), (0, 1), (4, 5)), ((1, 2), (2, 1), (4, 5), (5, 4)))
    other_samples = ((0, 1, 2, 3, 3),)
    other_data = (((0, 1, 0, 0, 0),),)
    state = prior_state(other_shape, other_samples, other_data, rng)
    for _ in range(100):
        state = iterate(other_shape, other_samples, other_data, state, rng)
    summary["four_species_chain_check"] = {
        "step_count": 100,
        "final_path_is_compatible": math.isfinite(log_density(
            statistics(other_shape, other_samples[0], state[0], state[1][0]), state[0],
        )),
    }
    assert summary["four_species_chain_check"]["final_path_is_compatible"]
    return summary, draws


def main():
    tree, log_path_density = factors_checks()
    mean_wait = clock_checks()
    summary, draws = posterior_checks(tree)
    print(json.dumps({
        "specified_growing_migrating_path_log_density": log_path_density,
        "panmictic_root_mean_wait": mean_wait,
        "posterior_rejection_draws": draws,
        "posterior_check": summary,
        "two_locus_chain_steps": 1000,
    }, indent=2))


if __name__ == "__main__":
    main()
