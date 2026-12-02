#!/usr/bin/env python3
"""Compare the quadratic seed search against direct order and fit enumeration."""

from fractions import Fraction
from itertools import combinations, product
import json
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
from choose_pair import choose_pair, fit_algorithm4, greedy_walk, legal_cuts
from choose_pair import tree_sse, unclipped_cut_scores


EXAMPLE = [
    [0, 60, 95, 73, 114],
    [60, 0, 81, 110, 64],
    [95, 81, 0, 62, 93],
    [73, 110, 62, 0, 72],
    [114, 64, 93, 72, 0],
]


def direct_walk(d, anchor, seed):
    remaining = [i for i in range(len(d)) if i not in (anchor, seed)]
    order = [seed]
    while remaining:
        remaining.sort()
        next_label = min(remaining, key=lambda i: d[order[-1]][i] - d[anchor][i])
        order.append(next_label)
        remaining.remove(next_label)
    return order


def direct_fit(d, anchor, backward):
    # Use already fitted distances, never the adjacent-cycle scoring formula.
    first, *later = reversed(backward)
    active = [anchor, first]
    fitted = {(anchor, first): Fraction(d[anchor][first])}
    prior = first
    all_unclipped = True
    for v in later:
        L = fitted[anchor, prior]
        u_observed, v_observed = d[prior][v], d[anchor][v]
        raw_a = (L + v_observed - u_observed) / 2
        raw_b = (u_observed + v_observed - L) / 2
        coordinates = product({Fraction(0), L, raw_a}, {Fraction(0), raw_b})
        a, b = min(
            ((a, b) for a, b in coordinates if 0 <= a <= L and b >= 0),
            key=lambda p: (p[0] + p[1] - v_observed) ** 2
            + (L - p[0] + p[1] - u_observed) ** 2,
        )
        all_unclipped &= a == raw_a and b == raw_b
        for x in active:
            if x == anchor:
                fitted[anchor, v] = a + b
                continue
            if x == prior:
                dist = L - a + b
            else:
                i, j = sorted((x, prior))
                q = (fitted[anchor, x] + L - fitted[i, j]) / 2
                dist = fitted[anchor, x] + a + b - 2 * min(a, q)
            fitted[tuple(sorted((x, v)))] = dist
        active.append(v)
        prior = v
    sse = sum((d[i][j] - value) ** 2 for (i, j), value in fitted.items())
    return sse, all_unclipped


def verify_case(d, anchor, seed, counts):
    baseline = direct_walk(d, anchor, seed)
    assert baseline == greedy_walk(d, anchor, seed)
    base_sse, good_baseline = direct_fit(d, anchor, baseline)
    reference = {tuple(baseline): base_sse}
    assert tree_sse(d, fit_algorithm4(d, anchor, baseline)) == base_sse
    counts["baselines"] += 1
    counts["clipped_baselines"] += not good_baseline
    for cycle in (baseline, baseline[::-1]):
        predicted_legal = legal_cuts(d, anchor, cycle)
        expected_scores = {}
        for cut in range(len(cycle)):
            candidate = cycle[cut + 1:] + cycle[:cut + 1]
            legal = candidate == direct_walk(d, anchor, candidate[0])
            assert legal == predicted_legal[cut]
            counts["cut_legality_checks"] += 1
            if legal:
                score, unclipped = direct_fit(d, anchor, candidate)
                counts["direct_fit_checks"] += 1
                if unclipped:
                    expected_scores[cut] = score
                    reference[tuple(candidate)] = score
        assert unclipped_cut_scores(d, anchor, cycle) == expected_scores
        counts["unclipped_cut_scores"] += len(expected_scores)
    order, score, tree = choose_pair(d, anchor, seed)
    assert reference[tuple(order)] == score == min(reference.values())
    assert tree_sse(d, tree) == score
    assert score <= base_sse
    counts["strict_baseline_improvements"] += score < base_sse


def matrix(n, off_diagonal):
    result = [[0] * n for _ in range(n)]
    for (i, j), value in zip(combinations(range(n), 2), off_diagonal, strict=True):
        result[i][j] = result[j][i] = value
    return result


def main():
    counts = dict.fromkeys([
        "baselines", "clipped_baselines", "cut_legality_checks", "direct_fit_checks",
        "unclipped_cut_scores", "strict_baseline_improvements",
    ], 0)
    for values in product((0, 1, 2), repeat=6):
        d = matrix(4, values)
        for anchor, seed in ((0, 1), (2, 3)):
            verify_case(d, anchor, seed, counts)
    rng = Random(40535)
    for n in range(3, 11):
        for trial in range(40):
            low = 12 if trial % 2 == 0 else 0
            d = matrix(n, (rng.randint(low, 24) for _ in range(n * (n - 1) // 2)))
            anchor, seed = rng.sample(range(n), 2)
            verify_case(d, anchor, seed, counts)
    verify_case(EXAMPLE, 0, 4, counts)
    assert direct_walk(EXAMPLE, 0, 4) == [4, 2, 3, 1]
    assert direct_walk(EXAMPLE, 0, 3) == [3, 4, 2, 1]
    assert direct_fit(EXAMPLE, 0, [4, 2, 3, 1]) == (10251, True)
    assert direct_fit(EXAMPLE, 0, [3, 4, 2, 1]) == (3978, True)
    assert choose_pair(EXAMPLE, 0, 4)[:2] == ([1, 4, 2, 3], 8266)
    print(json.dumps(counts, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
