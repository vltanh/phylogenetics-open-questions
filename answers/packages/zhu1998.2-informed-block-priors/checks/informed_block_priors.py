"""Exact Dirichlet learning on the finite matrix/block-count grid."""
from collections import defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import prod


def rising(value, length):
    return prod(value + k for k in range(length))


def moments(alpha, counts):
    return Fraction(prod(rising(a, c) for a, c in zip(alpha, counts))) / rising(sum(alpha), sum(counts))


def predictive_prior(alpha, observations):
    """Integrate soft observations using monomial coefficients of the likelihood."""
    alpha = tuple(map(Fraction, alpha))
    dimension = len(alpha)
    if dimension == 0 or min(alpha) <= 0:
        raise ValueError("Dirichlet shapes must be positive")
    coefficients = {(0,) * dimension: Fraction(1)}
    seen = 0
    for row in observations:
        row = tuple(map(Fraction, row))
        if len(row) != dimension or min(row) < 0 or not any(row):
            raise ValueError("every class likelihood row must be nonnegative and nonzero")
        updated = defaultdict(Fraction)
        for counts, coefficient in coefficients.items():
            for z, likelihood in enumerate(row):
                if likelihood:
                    key = counts[:z] + (counts[z] + 1,) + counts[z + 1:]
                    updated[key] += coefficient * likelihood
        coefficients = updated
        seen += 1

    posterior_total = 0
    result = [Fraction(0)] * dimension
    for counts, coefficient in coefficients.items():
        w = coefficient * moments(alpha, counts)
        posterior_total += w
        for z, count in enumerate(counts):
            result[z] += w * (alpha[z] + count)
    return tuple(q / (posterior_total * (sum(alpha) + seen)) for q in result)


def predictive_prior_known_blocks(block_alpha, observations):
    """Fit matrix classes separately when each training block count is known."""
    block_alpha = [tuple(map(Fraction, alpha)) for alpha in block_alpha]
    by_block = [[] for _ in block_alpha]
    for block, likelihood in observations:
        if not 0 <= block < len(block_alpha):
            raise ValueError("training block count outside the prior support")
        by_block[block].append(likelihood)

    total = sum(map(sum, block_alpha)) + sum(map(len, by_block))
    result = []
    for alpha, dataset in zip(block_alpha, by_block):
        share = (sum(alpha) + len(dataset)) / total
        result.extend(share * prior for prior in predictive_prior(alpha, dataset))
    return tuple(result)


def matching_grid(n, m):
    """Enumerate canonical matchings for small fixtures, grouped by block count."""
    result = defaultdict(list)
    for length in range(min(n, m) + 1):
        for row, col in product(combinations(range(n), length), combinations(range(m), length)):
            ordered = tuple(zip(row, col))
            blocks = bool(ordered) + sum(
                i != prev_i + 1 or j != prev_j + 1
                for (prev_i, prev_j), (i, j) in zip(ordered, ordered[1:])
            )
            result[blocks].append(ordered)
    return result


STATES = ((0, Fraction(1, 4)), (0, Fraction(3, 4)), (1, Fraction(1, 4)), (1, Fraction(3, 4)))


def matching_joint(prior, n, m, x, y, *, states=STATES):
    """Joint observed-sequence and true-matching masses in the equal-input fixture."""
    grid = matching_grid(n, m)
    background = Fraction(1, 2 ** (n + m))
    masses = defaultdict(Fraction)
    for (blocks, strength), class_mass in zip(states, prior, strict=True):
        alternatives = grid[blocks]
        if class_mass and not alternatives:
            raise ValueError("prior has mass on an infeasible block count")
        if not class_mass:
            continue
        for alignment in alternatives:
            odds = prod(1 + strength if x[i] == y[j] else 1 - strength for i, j in alignment)
            masses[alignment] += background * class_mass * odds / len(alternatives)
    return masses


def match_posteriors(joint, n, m):
    normalizer = sum(joint.values())
    return {
        (i, j): sum(mass for alignment, mass in joint.items() if (i, j) in alignment) / normalizer
        for i, j in product(range(n), range(m))
    }


def exact_risks(true_prior, inference_prior, *, n=2, m=2):
    """Return the expected full-matching zero-one loss and summed pair Brier loss."""
    empty = ()
    zero_one = Fraction(0)
    brier = Fraction(0)
    outcome_mass = Fraction(0)
    for x, y in product(product((0, 1), repeat=n), product((0, 1), repeat=m)):
        truth = matching_joint(true_prior, n, m, x, y)
        estimated = matching_joint(inference_prior, n, m, x, y)
        mode = min(estimated, key=lambda matching: (-estimated[matching], matching), default=empty)
        marginals = match_posteriors(estimated, n, m)
        for alignment, weight in truth.items():
            outcome_mass += weight
            zero_one += weight * (mode != alignment)
            brier += weight * sum((marginal - (event in alignment)) ** 2 for event, marginal in marginals.items())
    assert outcome_mass == 1
    return zero_one, brier
