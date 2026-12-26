"""Check the path identity, exact finite laws, and long-distance example."""

from fractions import Fraction
from itertools import combinations, product
import json
import math

import numpy as np

from path_triplets import lower_bound_kl, ordered_estimate, relative_probabilities, sample_panel


def check_telescoping():
    for helpers in range(1, 18):
        segments = tuple(Fraction(i * i % 23 + 1, 17) for i in range(helpers + 1))
        hairs = (0, *(Fraction(i * 5 % 11 + 1, 13) for i in range(helpers)), 0)

        def distance(i, j):
            return sum(segments[i:j]) + hairs[i] + hairs[j]

        positive = sum(distance(i, i + 2) for i in range(helpers))
        negative = sum(distance(i, i + 1) for i in range(1, helpers))
        assert positive - negative == sum(segments)


def law_for_fixed_subset(segments, hairs, kept):
    flipped = [
        (1 - math.exp(-length)) / 2
        for length in (*segments, *hairs[1:-1])
    ]
    law = {}
    for flips in product((-1, 1), repeat=len(flipped)):
        likelihood = math.prod(p if sign == -1 else 1 - p for sign, p in zip(flips, flipped))
        spine = np.cumprod((1, *flips[:len(segments)]))
        pendant = np.asarray((1, *flips[len(segments):], 1))
        leaf = spine * pendant
        for root in (-1, 1):
            key = tuple(root * int(leaf[i]) for i in kept)
            law[key] = law.get(key, 0) + likelihood / 2
    assert abs(sum(law.values()) - 1) < 1e-13
    return law


def check_gap_bound():
    segments = (0.2, 0.3, 0.4, 0.5, 0.6)
    hairs = (0, 0.5, 0.7, 0.4, 0.6, 0)
    shift = 0.25
    ratios = []
    for nhelpers in range(3):
        for subset in combinations(range(1, len(segments)), nhelpers):
            kept = (0, *subset, len(segments))
            gap, start = max((sum(segments[i:j]), i) for i, j in zip(kept, kept[1:]))
            changed = list(segments)
            changed[start] += shift
            a = law_for_fixed_subset(segments, hairs, kept)
            b = law_for_fixed_subset(changed, hairs, kept)
            kl = sum(w * math.log(w / b[key]) for key, w in a.items())
            limit = lower_bound_kl(gap, shift)
            assert 0 <= kl <= limit + 1e-14
            ratios.append(kl / limit)
    return max(ratios)


def local_likelihood_check(panel, triplet):
    spins = panel[:, triplet]
    u, v = spins[:, 0] * spins[:, 1], spins[:, 1] * spins[:, 2]
    estimated = relative_probabilities(u.mean(), v.mean(), (u * v).mean())
    actual = np.array([np.mean((u == a) & (v == b)) for a, b in product((-1, 1), repeat=2)])
    np.testing.assert_allclose(estimated, actual, atol=1e-15)
    return float(np.max(np.abs(estimated - actual)))


def main():
    check_telescoping()
    max_ratio = check_gap_bound()
    assert ordered_estimate([[1, 1, 1], [1, -1, 1]]) is None

    helpers = 39
    segments = 0.35 + 0.11 * (np.arange(helpers + 1) % 4)
    hairs = np.concatenate(([0.], 0.2 + 0.03 * (np.arange(helpers) % 7), [0.]))
    true_distance = float(sum(segments))
    panel = sample_panel(segments, hairs, 40000, 27)
    result = ordered_estimate(panel)
    assert result is not None
    assert abs(result.distance - true_distance) < 0.6
    empirical_law_error = max(
        local_likelihood_check(panel, [i, i + 1, i + 2]) for i in range(helpers)
    )
    print(json.dumps({
        "exact_rational_path_fixtures": 17,
        "fixed_subsets_in_gap_check": 11,
        "largest_observed_kl_over_bound": max_ratio,
        "site_count": len(panel),
        "helper_count": helpers,
        "endpoint_distance": true_distance,
        "overlapping_ml_endpoint_distance": result.distance,
        "endpoint_population_correlation": math.exp(-true_distance),
        "endpoint_empirical_correlation": float((panel[:, 0] * panel[:, -1]).mean()),
        "smallest_fitted_local_limb": result.minimum_limb,
        "max_local_likelihood_frequency_error": empirical_law_error,
    }, indent=2))


if __name__ == "__main__":
    main()
