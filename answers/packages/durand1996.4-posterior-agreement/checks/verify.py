"""Exhaust finite signed decisions and verify sharpness and posterior loss."""

import json
import sys
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from pathlib import Path
from random import Random

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
from posterior_agreement import (all_pairs, complete, confident_decisions, matching_pairs,
                                  marginals, pair)


def displays(lengths):
    def generate(seen):
        possible = [row for row, count in enumerate(seen) if count < lengths[row]]
        if not possible:
            yield ()
        for n in range(1, len(possible) + 1):
            for active in combinations(possible, n):
                remaining = tuple(count + (row in active) for row, count in enumerate(seen))
                column = tuple((row, seen[row]) for row in active)
                for suffix in generate(remaining):
                    yield (column,) + suffix

    return tuple(generate((0,) * len(lengths)))


def assert_constraints():
    total = Counter()
    for lengths in ((2, 2), (2, 1, 1), (2, 2, 1), (1, 1, 1, 1), (0, 1, 1)):
        edges = tuple(all_pairs(lengths))
        bits = {edge: 1 << i for i, edge in enumerate(edges)}

        def mask(selected):
            return sum(bits[edge] for edge in selected)

        masks = {mask(matching_pairs(display)) for display in displays(lengths)}
        for types in product((0, 1, 2), repeat=len(edges)):
            positive = {edge for edge, tag in zip(edges, types) if tag == 1}
            negative = {edge for edge, tag in zip(edges, types) if tag == 2}
            p, n = mask(positive), mask(negative)
            valid = any((h & p) == p and not (h & n) for h in masks)
            answer = complete(lengths, positive, negative)
            assert valid == (answer is not None)
            total["signed_constraint_families"] += 1
            if valid:
                h = mask(matching_pairs(answer))
                assert h in masks and h & p == p and not h & n
            else:
                for edge in edges:
                    trial_p = p & ~bits[edge]
                    trial_n = n & ~bits[edge]
                    if not any(h & trial_p == trial_p and not h & trial_n for h in masks):
                        p, n = trial_p, trial_n
                assert p.bit_count() + n.bit_count() <= len(lengths)
                total["short_infeasibility_witnesses"] += 1
    edge = ((0, 0), (1, 0))
    assert complete((1, 1), {edge}, {edge}) is None
    return total


def assert_sharpness():
    for k in range(2, 13):
        lengths = (2,) * k
        critical = {pair((i, 1), ((i + 1) % k, 0)) for i in range(k)}
        assert complete(lengths, critical, ()) is None
        posterior = []
        for missing in critical:
            result = complete(lengths, critical - {missing}, ())
            assert result is not None and matching_pairs(result) == critical - {missing}
            posterior.append((result, 1))
        probs = marginals(lengths, posterior)
        assert all(probs[edge] == 1 - F(1, k) for edge in critical)
        positive, negative = confident_decisions(probs, k)
        assert not positive and complete(lengths, positive, negative) is not None
    return Counter(sharp_threshold_row_counts=11)


def assert_risk():
    total = Counter()
    random = Random(2026)
    for lengths in ((2, 2), (2, 1, 1), (2, 2, 1), (1, 1, 1, 1)):
        candidates = displays(lengths)
        k = len(lengths)
        for _ in range(12):
            posterior = [(candidate, random.randint(1, 30))
                         for candidate in random.choices(candidates, k=random.randint(1, 5))]
            probabilities = marginals(lengths, posterior)
            for alpha in (F(1, k), F(1, k ** 2)):
                positive, negative = confident_decisions(probabilities, k, alpha)
                preferred = {edge: True for edge in positive} | {edge: False for edge in negative}
                weights = {edge: F(random.randint(1, 8), 3) for edge in preferred}
                solution = complete(lengths, positive, negative)
                assert solution is not None
                base = sum(weights[e] * min(probabilities[e], 1 - probabilities[e])
                           for e in preferred)
                whole_mass = sum(weight for _, weight in posterior)
                for candidate in candidates:
                    asserted = matching_pairs(candidate)
                    loss = sum(
                        weight * sum(weights[e] for e in preferred
                                     if (e in asserted) != (e in matching_pairs(truth)))
                        for truth, weight in posterior
                    ) / whole_mass if preferred else F(0)
                    wrong = [e for e in preferred if (e in asserted) != preferred[e]]
                    exact_gap = sum(weights[e] * abs(2 * probabilities[e] - 1) for e in wrong)
                    assert loss - base == exact_gap
                    assert loss - base >= (1 - 2 * alpha) * sum(weights[e] for e in wrong)
                    total["posterior_margin_identities"] += 1
                total["compatible_posterior_calls"] += 1
    return total


if __name__ == "__main__":
    counts = assert_constraints() + assert_sharpness() + assert_risk()
    print(json.dumps(dict(sorted(counts.items())), indent=2))
