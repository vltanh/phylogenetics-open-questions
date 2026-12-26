"""Verify the covariance propagation and two downstream Weighbor contrasts."""
from itertools import combinations
import json
from pathlib import Path

import numpy as np

from covariance import (
    Fit, additivity, contrast_covariance, fit_history, history_influence,
    jc_five_tip_patterns, partials, positivity,
)

PAIRS = list(combinations(range(5), 2))
PAIR_INDEX = {pair: i for i, pair in enumerate(PAIRS)}


def pair_index(a, b):
    return PAIR_INDEX[tuple(sorted((a, b)))]


def entry(i, j):
    return np.eye(len(PAIRS))[pair_index(i, j)]


def history(leaves, population):
    pilots = [Fit(lambda x, a=a, b=b: leaves[[a, b]], np.array([0.65]))
              for a, b in PAIRS]
    pilot_lengths = fit_history(pilots, population)
    helpers = []
    triples = []
    for i, j in PAIRS:
        def heuristic(k):
            left, right = pilot_lengths[pair_index(i, k)], pilot_lengths[pair_index(j, k)]
            return (left - right) ** 2 + left * right

        helper_scores = sorted((heuristic(k), k) for k in range(5) if k not in (i, j))
        assert helper_scores[1][0] - helper_scores[0][0] > 1e-5
        helpers.append(helper_scores[0][1])
        taxa = [i, j, helpers[-1]]
        triples.append(Fit(lambda x, taxa=taxa: leaves[taxa], np.full(3, 0.3)))

    def make_distances(points):
        return points[len(PAIRS):4 * len(PAIRS)].reshape(len(PAIRS), 3)[:, :2].sum(axis=1)

    def cherry_message(points):
        # Ranwez-Gascuel Eq. (5), for a prespecified merge of leaves 0 and 1.
        distances = make_distances(points)
        delta = sum(distances[pair_index(0, k)] - distances[pair_index(1, k)]
                    for k in (2, 3, 4)) / 3
        d01 = distances[pair_index(0, 1)]
        lengths = (d01 + np.array([delta, -delta])) / 2
        if np.any(lengths <= 0):
            raise ValueError("fixture left the interior cherry-length regime")
        return partials(lengths, leaves[:2]).prod(axis=0)

    def merged_fit(first, second):
        return Fit(lambda z: np.stack((cherry_message(z), leaves[first], leaves[second])),
                   np.full(3, 0.3))

    return pilots + triples + [merged_fit(2, 3), merged_fit(3, 4)], helpers


def main():
    patterns, leaves, law = jc_five_tip_patterns()
    np.testing.assert_allclose(law.sum(), 1.0, atol=1e-14)
    steps, helpers = history(leaves, law)
    count = 50000
    counts = count * law
    point = fit_history(steps, counts)
    influence = history_influence(steps, point, counts)
    frozen = history_influence(steps, point, counts, propagate=False)

    rng = np.random.default_rng(42)
    max_derivative_error = 0.
    for _ in range(8):
        tangent = law * rng.uniform(-1, 1, size=len(patterns))
        tangent -= tangent.sum() * law
        epsilon = 0.002
        a = fit_history(steps, count * (law + epsilon * tangent))
        b = fit_history(steps, count * (law - epsilon * tangent))
        finite_difference = (a - b) / (2 * epsilon)
        max_derivative_error = max(
            max_derivative_error, float(np.max(np.abs(finite_difference - tangent @ influence)))
        )
        np.testing.assert_allclose(finite_difference, tangent @ influence, atol=3e-4)

    # Influence of the desired pair sum, with the third branch omitted.
    pair_matrix = np.zeros((len(PAIRS), len(point)))
    for row in range(len(PAIRS)):
        first = len(PAIRS) + 3 * row
        pair_matrix[row, first:first+2] = 1
    distances = pair_matrix @ point
    distance_rows = influence @ pair_matrix.T
    cherry_difference = np.array([entry(0, k) - entry(1, k) for k in (2, 3, 4)])
    differences = np.diff(cherry_difference, axis=0)
    np.testing.assert_allclose(differences @ distances, 0., atol=1e-5)

    quartet = np.stack((
        (entry(0, 2) + entry(1, 3) - entry(0, 1) - entry(2, 3)) / 2,
        (entry(0, 3) + entry(1, 2) - entry(0, 1) - entry(2, 3)) / 2,
    ))
    length, variance, weights = positivity(distances, distance_rows, quartet, counts)
    np.testing.assert_allclose(length, 0.28, atol=1e-5)
    np.testing.assert_allclose(weights.sum(), 1.0)
    joint = contrast_covariance(distance_rows @ quartet.T, counts)
    assert abs(joint[0, 1]) > 1e-4
    equal_weights = np.full(2, 0.5)
    assert variance <= (equal_weights @ joint @ equal_weights) / count + 1e-14
    split = joint[0, 0] + joint[1, 1] - 2 * joint[0, 1]
    np.testing.assert_allclose(weights[0], (joint[1, 1] - joint[0, 1]) / split)

    # The downstream path length depends on the fitted cherry lengths.
    downstream = np.zeros(len(point))
    downstream[-6:-4] = 1
    with_upstream = float(contrast_covariance(influence @ downstream[:, None], counts).item())
    without_upstream = float(contrast_covariance(frozen @ downstream[:, None], counts).item())
    assert abs(with_upstream / without_upstream - 1) > 0.02

    sampled_counts = rng.multinomial(count, law)
    sampled = fit_history(steps, sampled_counts)
    sampled_rows = history_influence(steps, sampled, sampled_counts) @ pair_matrix.T
    chi_square = additivity(pair_matrix @ sampled, sampled_rows, differences, sampled_counts)
    change_of_basis = np.array([[2., 3.], [-1., 1.]])
    np.testing.assert_allclose(
        chi_square, additivity(pair_matrix @ sampled, sampled_rows,
                               change_of_basis @ differences, sampled_counts), rtol=1e-10
    )

    output = {
        "checks": {"finite_difference_directions": 8, "synthetic_patterns": len(law)},
        "helper_taxa_for_lexicographic_pairs": helpers,
        "max_derivative_error": max_derivative_error,
        "positivity": {"length": length, "covariance_sqrt_n": joint.tolist(),
                       "gls_weights": weights.tolist(), "estimated_length_variance": variance},
        "downstream_pair_sum": {"variance_sqrt_n_with_propagation": with_upstream,
                                  "variance_sqrt_n_frozen_upstream": without_upstream},
        "sampled_cherry_additivity_chi_square": chi_square,
    }
    print(json.dumps(output, indent=2))
    return output


if __name__ == "__main__":
    main()
