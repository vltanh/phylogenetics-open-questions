"""Independent rational beta integration, endpoint certificates and finite risk."""
from fractions import Fraction
from itertools import product
from math import comb
from random import Random

from prior import (ONE, UNIFORM, ZERO, atom_likelihood, beta_branch_means,
                   beta_likelihood, beta_shift, count_accuracy, likelihood,
                   map_accuracy, map_trees, robust_winners, scores_for_counts,
                   site_probabilities)


def polynomial_beta(n, count, a, b, extra=0):
    """Alternating binomial integral in an independent polynomial basis."""
    return sum(Fraction(comb(count, j), 3 ** (n - count))
               * Fraction(-2, 3) ** j * beta_shift(a, b, n - count + j + extra, 0)
               for j in range(count + 1))


def check_betas():
    checks = 0
    for a, b, n in product(range(1, 5), range(1, 5), range(12)):
        prev = ZERO
        for count in range(n + 1):
            weight = beta_likelihood(n, count, a, b)
            assert weight == polynomial_beta(n, count, a, b) > prev
            mean, time = beta_branch_means(n, count, a, b)
            assert mean == polynomial_beta(n, count, a, b, extra=1) / weight
            assert 0 < mean < 1 and time > 0
            prev = weight
            checks += 1
    print(f"{checks} exact positive beta integrals, means and ordering checks")


def check_robustness():
    rng = Random(200706)
    comparisons = 0
    for _ in range(180):
        n = rng.randrange(1, 15)
        a, b = sorted(rng.sample(range(n + 1), 2))
        counts = (a, b - a, n - b)
        raw = [rng.randrange(1, 9) for _ in range(3)]
        probs = [Fraction(v, sum(raw)) for v in raw]
        lo, hi = sorted(Fraction(x, 11) for x in rng.sample(range(1, 11), 2))
        robust = robust_winners(counts, probs, (lo, hi))
        ends = [map_trees([p * likelihood(n, c, x) for p, c in zip(probs, counts)])
                for x in (lo, hi)]
        assert set(robust) == set(ends[0]) & set(ends[1])
        for _ in range(8):
            knots = [(1 - f) * lo + f * hi for f in
                     (Fraction(rng.randrange(0, 12), 11) for _ in range(4))]
            weights = [rng.randrange(1, 6) for _ in knots]
            prior = [(x, Fraction(y, sum(weights))) for x, y in zip(knots, weights)]
            winners = map_trees([p * atom_likelihood(n, c, prior)
                                 for p, c in zip(probs, counts)])
            assert set(robust) <= set(winners)
            comparisons += 1
    print(f"180 sharp endpoint tests and {comparisons} exact finite mixtures")


def check_accuracy():
    checks = 0
    for n, survival, true in product(range(10), (Fraction(1, 8), Fraction(1, 2), Fraction(7, 8)), range(3)):
        shared_beta = lambda counts: map_trees(scores_for_counts(counts, UNIFORM, [(2, 5)] * 3))
        direct = map_accuracy(n, true, survival, shared_beta)
        by_counts = count_accuracy(n, survival)
        assert direct == by_counts
        if n <= 6:
            brute = ZERO
            p = site_probabilities(true, survival)
            for reported in product(range(3), repeat=n):
                winners = shared_beta(tuple(reported.count(i) for i in range(3)))
                if true in winners:
                    weight = ONE
                    for tip in reported:
                        weight *= p[tip]
                    brute += weight / len(winners)
            assert brute == direct
        checks += 1
    print(f"{checks} exact finite-sample risk comparisons")


def influence_examples():
    unequal = (Fraction(3, 5), Fraction(1, 5), Fraction(1, 5))
    short = [(9, 1)] * 3
    long = [(1, 3)] * 3
    true_survival = Fraction(1, 2)
    short_rule = lambda counts: map_trees(scores_for_counts(counts, unequal, short))
    long_rule = lambda counts: map_trees(scores_for_counts(counts, unequal, long))
    assert [map_accuracy(1, i, true_survival, short_rule) for i in range(3)] == [ONE, ZERO, ZERO]
    assert [map_accuracy(1, i, true_survival, long_rule) for i in range(3)] == [Fraction(2, 3)] * 3
    different = [(1, 100), (1, 100), (100, 1)]
    assert map_trees(scores_for_counts((1, 1, 0), UNIFORM, different)) == (2,)
    print("share-prior accuracy 0 vs 2/3 on rare tree; topology-specific unobserved MAP verified")


if __name__ == "__main__":
    check_betas()
    check_robustness()
    check_accuracy()
    influence_examples()
