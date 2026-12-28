"""Compare the scaled forward computation and recovery with enumerated path laws."""

from itertools import product
from math import exp, isclose, prod
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "code"))
from rate_hmm import effective_rate, forward_loglik, mismatch_probability, pair_loglik, recover


def path_probability(emissions, stationary, persistence):
    rate_states = range(len(stationary))
    total = 0.0
    for path in product(rate_states, repeat=len(emissions)):
        term = stationary[path[0]] * prod(row[c] for c, row in zip(path, emissions))
        for before, after in zip(path, path[1:]):
            term *= persistence * (before == after) + (1 - persistence) * stationary[after]
        total += term
    return total


def triple_law(probabilities, pi, persistence):
    return [
        path_probability([
            tuple(p if y else 1 - p for p in probabilities)
            for y in observation
        ], (1 - pi, pi), persistence)
        for observation in product((0, 1), repeat=3)
    ]


def check_forward():
    emissions = [(0.25, 0.4, 0.7), (0.15, 0.6, 0.3), (0.3, 0.1, 0), (0.8, 0.6, 0.9)]
    stationary = [0.17, 0.29, 0.54]
    for persistence in (0, 0.25, 0.73, 1):
        computed = exp(forward_loglik(emissions, stationary, persistence))
        assert isclose(computed, path_probability(emissions, stationary, persistence), rel_tol=1e-13)


def check_recovery():
    count = 0
    for link, gamma, rates, pi, persistence, distance, design in product(
        ("rational", "exponential"), (0, 0.07, 0.4, 1.0),
        ((0, 1.4), (0.35, 2.0), (0.7, 1.8)),
        (0.27, 0.5, 0.72), (0.62, 0.85),
        (0.23, 0.81), ((0.4, 0.8), (0.7, 1.3, 1.8)),
    ):
        p, q = design[0], design[-1]
        u = [
            tuple(mismatch_probability(distance, effective_rate(link, gamma, phase, r)) for r in rates)
            for phase in (p, q)
        ]
        laws = [triple_law(emissions, pi, persistence ** len(design)) for emissions in u]
        computed = recover(len(design), distance, p, q, *laws, link)
        for a, b in zip((pi, persistence, gamma, *rates),
                        (computed["pi"], computed["persistence"], computed["gamma"], *computed["rates"])):
            assert isclose(a, b, abs_tol=5e-7), (link, gamma, rates, computed)
        count += 1
    return count


def check_cross_link():
    p, alpha = 0.5, 0.7
    implied_betas = []
    for r in (0.3, 1.2):
        x = effective_rate("rational", alpha, p, r)
        y = effective_rate("rational", alpha, 2 * p, r)
        assert isclose(y, 2 * x / (1 + alpha * x))
        implied_betas.append((2 * x - y) / x ** 2)
    assert implied_betas[0] > implied_betas[1] > 0

    mismatches = [1, 0, 0, 1, 1, 0]
    rates, weights = (0.3, 1.2), (0.65, 0.35)
    for link in ("rational", "exponential"):
        emissions = []
        for i, mismatch in enumerate(mismatches):
            probs = [
                mismatch_probability(0.4, effective_rate(link, alpha, (p, 2 * p)[i % 2], rate))
                for rate in rates
            ]
            emissions.append(probs if mismatch else [1 - prob for prob in probs])
        value = pair_loglik(mismatches, (p, 2 * p), rates, weights, 0.78, 0.4, alpha, link)
        assert isclose(exp(value), path_probability(emissions, weights, 0.78), abs_tol=1e-14)


def check_block_marginals():
    multipliers, rates = (0.4, 0.8), (0.3, 1.2)
    pi, persistence, distance, gamma = 0.35, 0.78, 0.4, 0.5
    phase_length = len(multipliers)
    for link in ("rational", "exponential"):
        laws = [dict.fromkeys(product((0, 1), repeat=3), 0.0) for _ in multipliers]
        for outcomes in product((0, 1), repeat=3 * phase_length):
            mass = exp(pair_loglik(outcomes, multipliers, rates, (1 - pi, pi),
                                  persistence, distance, gamma, link))
            for phase, law in enumerate(laws):
                law[outcomes[phase::phase_length]] += mass
        for phase, law in enumerate(laws):
            emissions = tuple(
                mismatch_probability(distance, effective_rate(link, gamma, multipliers[phase], rate))
                for rate in rates
            )
            expected = triple_law(emissions, pi, persistence ** phase_length)
            assert all(isclose(a, b, abs_tol=1e-14) for a, b in zip(law.values(), expected))


if __name__ == "__main__":
    check_forward()
    check_cross_link()
    check_block_marginals()
    print("Forward likelihood, block marginals, and cross-link checks passed.")
    print(f"{check_recovery()} exact triple-law recovery cases passed.")
