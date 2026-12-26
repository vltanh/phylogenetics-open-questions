"""Exact finite checks for the paired-stem score and its calibration algorithm."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from random import Random


PAIR_CLASSES = (F(1, 4), F(1, 2), F(1, 6), F(1, 12))
PAIR_ODDS = tuple(4 * x for x in PAIR_CLASSES)


def parameters(length):
    return F(length, length + 2), F(length, length + 1)


def pair_edges(length, m, center):
    for d in range(2, min(m + 1, center, length - 1 - center) + 1):
        yield center - d, center + d


def centered_path_odds(word, m):
    length = len(word)
    p, _ = parameters(length)
    for center in range(length):
        value = 1 / p**3
        for j, (left, right) in enumerate(pair_edges(length, m, center), 1):
            value *= PAIR_ODDS[word[left] ^ word[right]] / p**2
            yield j, value


def collapsed_raw_scores(word, m):
    length = len(word)
    p, r = parameters(length)
    gamma = (1 - p) ** 2 * p**length / ((1 - r) * r**length)
    weight = F(2, m * (m + 1))
    paths = tuple(centered_path_odds(word, m))
    return (
        gamma * sum(weight * (m - j + 1) * odds for j, odds in paths),
        gamma * weight * max(odds for _, odds in paths),
    )


def grammar_raw_scores(word, m):
    """Evaluate separate query fragments through outside-in grammar emissions."""
    length = len(word)
    p, r = parameters(length)
    scores = []
    for first in range(m):
        for last in range(first, m):
            depth = last - first + 1
            span = 2 * depth + 3
            for prefix in range(length - span + 1):
                suffix = length - span - prefix
                probability = F(2, m * (m + 1)) * (1 - p) ** 2 * (p / 4) ** (
                    prefix + suffix
                )
                for k in range(depth):
                    left = prefix + k
                    right = prefix + span - 1 - k
                    probability *= PAIR_CLASSES[word[left] ^ word[right]] / 4
                probability /= 4**3
                scores.append(probability)
    null = (1 - r) * (r / 4) ** length
    return sum(scores) / null, max(scores) / null


def one_center_survivors(m, length, threshold, pair_odds=PAIR_ODDS):
    """Exact strict-cutoff algorithm with integer path counts and class-count states."""
    if m < 1 or length < 2 * m + 3:
        raise ValueError("A full-depth center must fit in the target")
    pair_odds = tuple(map(F, pair_odds))
    if len(pair_odds) != 4 or sum(pair_odds) != 4 or min(pair_odds) <= 0:
        raise ValueError("Use four positive pair odds with mean one")
    p, _ = parameters(length)
    current = {(0, 0, 0, 0): (1, 1 / p**3)}
    step_odds = tuple(ratio / p**2 for ratio in pair_odds)
    for _ in range(m):
        next_layer = {}
        for counts, (mass, odds) in current.items():
            for g, ratio in enumerate(step_odds):
                value = odds * ratio
                if value <= threshold:
                    advanced = list(counts)
                    advanced[g] += 1
                    key = tuple(advanced)
                    previous_mass, _ = next_layer.get(key, (0, value))
                    next_layer[key] = (previous_mass + mass, value)
        current = next_layer
    return F(sum(mass for mass, _ in current.values()), 4**m)


def center_maxima(m, length):
    p, _ = parameters(length)
    for path in product(range(4), repeat=m):
        value = 1 / p**3
        candidates = []
        for g in path:
            value *= PAIR_ODDS[g] / p**2
            candidates.append(value)
        yield max(candidates)


def binary_rank(rows):
    """Row rank over the two-element field."""
    basis = {}
    for row in rows:
        while row:
            pivot = row.bit_length()
            if pivot not in basis:
                basis[pivot] = row
                break
            row ^= basis[pivot]
    return len(basis)


def verify():
    recursions = forest_checks = calibration_checks = moment_checks = 0
    random = Random(200803)
    for length in range(5, 12):
        if length == 5:
            words = product(range(4), repeat=length)
        else:
            words = (tuple(random.randrange(4) for _ in range(length)) for _ in range(120))
        for word in words:
            for m in range(1, (length - 3) // 2 + 2):
                assert collapsed_raw_scores(word, m) == grammar_raw_scores(word, m)
                recursions += 2

    for length in range(5, 31):
        for m in range(1, (length - 3) // 2 + 1):
            all_edges = [tuple(pair_edges(length, m, b)) for b in range(length)]
            for edges_a, edges_b in combinations(all_edges, 2):
                rows = [(1 << left) | (1 << right) for left, right in edges_a + edges_b]
                assert binary_rank(rows) == len(rows)
                forest_checks += 1

    for m in range(1, 8):
        length = 3 * m + 11
        maxima = Counter(center_maxima(m, length))
        levels = sorted(maxima)
        selected = sorted({F(0), levels[-1] + 1, *levels[:: max(1, len(levels) // 24)]})
        for cut in selected:
            expected = F(sum(n for value, n in maxima.items() if value <= cut), 4**m)
            assert one_center_survivors(m, length, cut) == expected
            calibration_checks += 1

        weights = [F(2 * (m - j + 1), m * (m + 1)) for j in range(1, m + 1)]
        first = second = F(0)
        for pair_classes in product(range(4), repeat=m):
            value, mixture = F(1), F(0)
            for g, weight in zip(pair_classes, weights):
                value *= PAIR_ODDS[g]
                mixture += weight * value
            first += mixture
            second += mixture**2
        moment = sum(odds**2 for odds in PAIR_ODDS) / 4
        covariance_sum = sum(
            wi * wj * (moment ** min(i, j) - 1)
            for i, wi in enumerate(weights, start=1)
            for j, wj in enumerate(weights, start=1)
        )
        assert first == 4**m
        assert second / 4**m - 1 == covariance_sum > 0
        moment_checks += 1

    print(f"Checked {recursions} word-score identities, {forest_checks} forest ranks, "
          f"{calibration_checks} exact center tails, and {moment_checks} variance formulas.")


if __name__ == "__main__":
    verify()
