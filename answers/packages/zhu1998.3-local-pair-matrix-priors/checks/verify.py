"""Compare block likelihoods and pair-specific label posteriors with enumeration."""
from collections import defaultdict
from fractions import Fraction
from itertools import combinations, product
from random import Random

from local_pair_priors import (
    Model,
    UNSET,
    block_counts,
    independent_collapse,
    log_odds_inputs,
    posterior,
    recover_local_labels,
)


def matching_lists(n, m):
    for length in range(min(n, m) + 1):
        x_sets = list(combinations(range(1, n + 1), length))
        y_sets = list(combinations(range(1, m + 1), length))
        for xs, ys in product(x_sets, y_sets):
            matching = list(zip(xs, ys))
            blocks = bool(matching) + sum(
                i != a + 1 or j != b + 1 for (a, b), (i, j) in zip(matching, matching[1:])
            )
            yield matching, blocks


def brute(n, m, block_prior, models):
    matchings = [(a, k) for a, k in matching_lists(n, m) if k < len(block_prior)]
    counts = [sum(b == k for _, b in matchings) for k in range(len(block_prior))]
    by_model, events = [], []
    for model in models:
        block = [0] * len(counts)
        match = defaultdict(Fraction)
        for alignment, k in matchings:
            base = model.background_weight * block_prior[k] / counts[k]
            for labels in product(*(range(len(model.odds[cell])) for cell in alignment)):
                weight = base
                previous = UNSET
                for cell, label in zip(alignment, labels):
                    weight *= model.transitions[cell][previous][label] * model.odds[cell][label]
                    previous = label
                block[k] += weight
                for (i, j), label in zip(alignment, labels):
                    match[i, j, label] += weight
        by_model.append(block)
        events.append(match)
    evidence = sum(sum(values) for values in by_model)
    return (
        evidence,
        [tuple(value / evidence for value in values) for values in by_model],
        [{event: value / evidence for event, value in mass.items() if value} for mass in events],
    )


def normalize(values):
    denom = sum(values)
    return tuple(Fraction(value, denom) for value in values)


def equal_input(background, strength):
    return {
        (a, b): pa * ((1 - strength) * pb + strength * (a == b))
        for a, pa in background.items()
        for b, pb in background.items()
    }


def random_models(rng, x, y, *, independent):
    model_priors = normalize([rng.randrange(1, 4) for _ in range(2)])
    models, cell_priors = [], []
    for pi in model_priors:
        p = dict(zip((0, 1), normalize([rng.randrange(1, 5), rng.randrange(1, 5)])))
        emissions = [equal_input(p, Fraction(rng.randrange(5), 4)) for _ in range(rng.randrange(1, 4))]
        count = len(emissions)
        background, odds = log_odds_inputs(x, y, p, p, emissions)
        priors = {cell: normalize([rng.randrange(1, 4) for _ in range(count)]) for cell in odds}
        kernel = {
            cell: {
                label: priors[cell] if independent or label == UNSET
                else normalize([rng.randrange(1, 4) for _ in range(count)])
                for label in range(UNSET, count)
            }
            for cell in odds
        }
        models.append(Model(pi * background, odds, kernel))
        cell_priors.append(priors)
    return models, cell_priors


def main():
    rng = Random(19983)
    comparisons = 0
    for _ in range(400):
        n, m = rng.randrange(5), rng.randrange(5)
        x, y = [rng.randrange(2) for _ in range(n)], [rng.randrange(2) for _ in range(m)]
        cap = rng.randrange(min(n, m) + 1)
        possible_counts = {k for _, k in matching_lists(n, m)}
        expected_counts = [sum(k == b for _, k in matching_lists(n, m)) for b in range(cap + 1)]
        assert block_counts(n, m, cap) == expected_counts
        block_prior = normalize([rng.randrange(1, 4) if k in possible_counts else 0 for k in range(cap + 1)])
        for independent in (False, True):
            models, priors = random_models(rng, x, y, independent=independent)
            expected = brute(n, m, block_prior, models)
            exact = posterior(n, m, block_prior, models)
            assert exact == expected
            if independent:
                collapsed = [independent_collapse(model, prior) for model, prior in zip(models, priors)]
                reduced = posterior(n, m, block_prior, collapsed)
                assert reduced[:2] == expected[:2]
                assert [
                    recover_local_labels(masses, model.odds, prior)
                    for masses, model, prior in zip(reduced[2], models, priors)
                ] == expected[2]
            comparisons += 1

    # Sum the predictive law over every possible pair of observed length-two sequences.
    predictive = 0
    p = {0: Fraction(2, 3), 1: Fraction(1, 3)}
    emissions = [equal_input(p, Fraction(1, 3)), equal_input(p, Fraction(2, 3))]
    for x, y in product(product((0, 1), repeat=2), repeat=2):
        background, odds = log_odds_inputs(x, y, p, p, emissions)
        kernel = {
            (i, j): {
                UNSET: (Fraction(i, 3), 1 - Fraction(i, 3)),
                0: (Fraction(3, 4), Fraction(1, 4)),
                1: (Fraction(1, 3), Fraction(2, 3)),
            }
            for i, j in odds
        }
        predictive += posterior(2, 2, (Fraction(1, 2), Fraction(1, 2)), [Model(background, odds, kernel)])[0]
    assert predictive == 1
    print(f"{comparisons:,} Bayesian path comparisons, 400 exact collapses, and a predictive normalization check passed")


if __name__ == "__main__":
    main()
