"""Inference with rational inputs on matching finite gene-tree alphabets."""
from collections import defaultdict
from fractions import Fraction
from math import comb, prod

ZERO = Fraction(0)
ONE = Fraction(1)


def mixture(p, h, eps):
    return tuple((1 - eps) * a + eps * b for a, b in zip(p, h))


def tv(p, q):
    return sum((abs(a - b) for a, b in zip(p, q)), ZERO) / 2


def minimum_discordance(clean, observed):
    """Smallest epsilon such that observed >= (1-epsilon) clean."""
    return max(1 - Fraction(b, a) for a, b in zip(clean, observed) if a)


def intersection(p, q, eps):
    """Construct an observed law compatible with both models, if feasible."""
    envelope = [(1 - eps) * max(a, b) for a, b in zip(p, q)]
    residual = 1 - sum(envelope)
    if residual < 0:
        return None
    envelope[0] += residual
    return tuple(envelope)


def pairwise_test(p, q, eps, observed):
    """Midpoint test based on the region in which p is more likely than q."""
    event = [i for i, (a, b) in enumerate(zip(p, q)) if a > b]
    lower_p = (1 - eps) * sum(p[i] for i in event)
    upper_q = (1 - eps) * sum(q[i] for i in event) + eps
    if lower_p <= upper_q:
        return None
    threshold = Fraction(lower_p + upper_q, 2)
    if not observed:
        raise ValueError("The midpoint test requires observations.")
    observed_rate = Fraction(sum(x in event for x in observed), len(observed))
    return observed_rate > threshold


def dirichlet_moment(alpha, counts):
    numerator = prod(prod(a + i for i in range(k)) for a, k in zip(alpha, counts))
    denominator = prod(sum(alpha) + i for i in range(sum(counts)))
    return Fraction(numerator, denominator)


def count_coefficients(clean, eps, rows, cap=None, force_anomalous=frozenset()):
    """Integrate the clean loci first and retain anomaly counts by topology."""
    n = len(rows)
    if cap is None:
        cap = n
    states = {(0,) * len(clean): ONE}
    for i, likelihood in enumerate(rows):
        next_layer = defaultdict(Fraction)
        clean_factor = (1 - eps) * sum(p * l for p, l in zip(clean, likelihood))
        more = [(g, eps * l) for g, l in enumerate(likelihood) if eps * l]
        for counts, coefficient in states.items():
            if i not in force_anomalous and clean_factor:
                next_layer[counts] += coefficient * clean_factor
            if sum(counts) < cap:
                for g, factor in more:
                    step = counts[:g] + (counts[g] + 1,) + counts[g + 1:]
                    next_layer[step] += coefficient * factor
        states = next_layer
    return states


def anomalous_histogram(clean, eps, alpha, rows, cap=None, force_anomalous=frozenset()):
    output = defaultdict(Fraction)
    for counts, coefficient in count_coefficients(clean, eps, rows, cap, force_anomalous).items():
        output[sum(counts)] += coefficient * dirichlet_moment(alpha, counts)
    return dict(output)


def truncation_error(eps, rows, cap):
    n = len(rows)
    binomial_tail = sum((comb(n, d) * eps ** d * (1 - eps) ** (n - d)
                         for d in range(cap + 1, n + 1)), ZERO)
    return binomial_tail * prod(max(row) for row in rows)


def posterior(candidates, tree_prior, rates, alpha, rows):
    """Output exact species weights, anomaly-count law, and flag probabilities."""
    trees = [ZERO] * len(candidates)
    counts = defaultdict(Fraction)
    flag_weights = [ZERO] * len(rows)
    for i, (clean, weight) in enumerate(zip(candidates, tree_prior)):
        for eps, probability in rates:
            prior = weight * probability
            law = anomalous_histogram(clean, eps, alpha, rows)
            trees[i] += prior * sum(law.values())
            for number, mass in law.items():
                counts[number] += prior * mass
            for j in range(len(rows)):
                forced = anomalous_histogram(clean, eps, alpha, rows, force_anomalous={j})
                flag_weights[j] += prior * sum(forced.values())
    normalizer = sum(trees)
    if normalizer <= 0:
        raise ValueError("Zero evidence leaves the posterior undefined.")
    return (tuple(x / normalizer for x in trees),
            {k: x / normalizer for k, x in counts.items()},
            tuple(x / normalizer for x in flag_weights))


def species_triple(tree, survival):
    survival = Fraction(survival)
    return tuple(1 - 2 * survival / 3 if i == tree else survival / 3 for i in range(3))
