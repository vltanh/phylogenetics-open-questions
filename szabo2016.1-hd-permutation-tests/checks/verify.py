#!/usr/bin/env python3
"""Independent finite audits of the HD automaton and labelled permutation DP.

These checks use literal degapping/substrings and explicit permutations as the
oracle. They do not establish the unrestricted theorems or run Lean.
"""

from collections import Counter
from fractions import Fraction
from itertools import permutations, product
import json
from math import factorial
from pathlib import Path
import random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "solver"))
from hd_permutation import (StateLimitExceeded, advance, build_problem,
                            exact_distribution, exact_test, exhaustive_distribution,
                            literal_mask, make_statistic, monte_carlo_test,
                            one_row_probability, permitted_orders)


def literal(rows, order):
    mask = 0
    for i, row in enumerate(rows):
        nongap = [row[j].upper() for j in order if row[j] != "-"]
        if any(a == "H" and b == "D" for a, b in zip(nongap, nongap[1:])):
            mask |= 1 << i
    return mask


def brute_distribution(rows, strata=None):
    width = len(rows[0])
    if strata is None:
        strata = [0] * width
    masses = Counter()
    for order in permutations(range(width)):
        if all(strata[i] == strata[order[i]] for i in range(width)):
            masses[literal(rows, order)] += 1
    return masses


def compare(rows, strata=None):
    problem = build_problem(rows, strata)
    got = exact_distribution(problem)
    expected = brute_distribution(rows, strata)
    assert got.counts == dict(expected), (rows, strata, got.counts, expected)
    assert sum(expected.values()) == got.denominator
    assert got.visited_states <= got.state_bound
    assert exhaustive_distribution(problem) == expected
    return got


def main():
    counts = Counter()
    alphabet = "HDX-"
    # The automaton must count HD after deleting gaps, including H---D.
    for length in range(8):
        for letters in product(alphabet, repeat=length):
            seen = pending = 0
            for letter in letters:
                seen, pending = advance(seen, pending, int(letter == "H"),
                                        int(letter == "D"), int(letter == "-"))
                assert seen & pending == 0
            word = "".join(letters).replace("-", "")
            assert seen == int("HD" in word)
            if not seen:
                assert pending == int(word.endswith("H"))
            counts["literal_automaton_words"] += 1
    # Exhaust every pair of short rows, including every pattern of gaps.
    for length in range(4):
        for flattened in product(alphabet, repeat=2 * length):
            rows = ["".join(flattened[:length]), "".join(flattened[length:])]
            compare(rows)
            counts["exhaustive_two_row_matrices"] += 1
    rng = random.Random(20261129)
    for trial in range(120):
        row_count = rng.randrange(1, 6)
        width = rng.randrange(0, 8)
        rows = ["".join(rng.choice(alphabet) for _ in range(width)) for _ in range(row_count)]
        strata = None if trial % 2 == 0 else [rng.randrange(3) for _ in range(width)]
        compare(rows, strata)
        counts["random_gapped_stratified_matrices"] += 1
    for rows, strata in [(["HHDDXX", "--HDXX"], None),
                         (["HHDDXX", "--HDXX"], [0, 1, 0, 1, 0, 1]),
                         (["HHHHHH", "------"], None),
                         (["H--D", "-H-D"], [0, 1, 1, 0]),
                         (["hdE--", "AHDGH"], [0, 1, 1, 0, 1])]:
        compare(rows, strata)
        counts["duplicate_and_boundary_matrices"] += 1
    # Different proof: inclusion-exclusion on disjoint labelled HD adjacencies.
    for h in range(8):
        for d in range(8 - h):
            for other in range(8 - h - d):
                for gaps in range(8 - h - d - other):
                    row = "H" * h + "D" * d + "X" * other + "-" * gaps
                    distribution = exact_distribution(build_problem([row]))
                    probability = Fraction(distribution.counts.get(1, 0), distribution.denominator)
                    assert one_row_probability(row) == probability
                    counts["single_row_marginal_cases"] += 1
    # Literal graph reduction: each arc (u,v) produces one H...D row.
    for n in range(1, 5):
        possible = [(u, v) for u in range(n) for v in range(n) if u != v]
        graph_codes = range(1 << len(possible)) if n <= 3 else [rng.randrange(1 << len(possible)) for _ in range(64)]
        for code in graph_codes:
            arcs = {edge for i, edge in enumerate(possible) if code >> i & 1}
            rows = ["".join("H" if j == u else "D" if j == v else "X" for j in range(n))
                    for u, v in sorted(arcs)] or ["X" * n]
            distribution = exact_distribution(build_problem(rows))
            expected_hamilton = 0
            for order in permutations(range(n)):
                adjacent = list(zip(order, order[1:]))
                arc_count = sum(edge in arcs for edge in adjacent)
                assert literal(rows, order).bit_count() == arc_count
                expected_hamilton += all(edge in arcs for edge in adjacent)
                counts["literal_graph_permutations"] += 1
            tail = sum(weight for mask, weight in distribution.counts.items() if mask.bit_count() >= n - 1)
            assert tail == expected_hamilton
            counts["directed_graphs"] += 1
    # Exact conditional marginal probabilities are also valid with fixed strata.
    scan_examples = [(["H-DAXH", "H-DXAD", "X-HDDX", "X-HXDA"], None),
                     (["H-DAXH", "H-DXAD", "X-HDDX", "X-HXDA"], list("AABAAB")),
                     (["HDXX", "XHDX", "XXHD", "DXXH"], [0, 1, 0, 1])]
    for rows, strata in scan_examples:
        problem = build_problem(rows, strata)
        clades = [[0, 1], [2, 3], [0, 1, 2, 3]]
        distribution = exact_distribution(problem)
        for mode in ("scan", "centered_scan"):
            statistic = make_statistic(problem, mode, clades, 2)
            if mode == "centered_scan":
                expected_marginals = [sum(weight for mask, weight in distribution.counts.items() if mask >> i & 1)
                                      for i in range(4)]
                for mask, size, baseline in zip(statistic.masks, statistic.sizes, statistic.baselines):
                    numerator = sum(expected_marginals[i] for i in range(4) if mask >> i & 1)
                    assert baseline == Fraction(numerator, size * distribution.denominator)
            score_histogram = Counter()
            for mask, weight in distribution.counts.items():
                score_histogram[statistic(mask)] += weight
            # Every exact upper-tail p-value has the finite rank property, ties included.
            p_histogram = Counter()
            for score, weight in score_histogram.items():
                p = Fraction(sum(w for other, w in score_histogram.items() if other >= score), distribution.denominator)
                p_histogram[p] += weight
            for p in p_histogram:
                rejection_weight = sum(w for other, w in p_histogram.items() if other <= p)
                assert Fraction(rejection_weight, distribution.denominator) <= p
                counts["conditional_rank_thresholds"] += 1
            result = exact_test(problem, statistic)
            observed = statistic(literal(rows, range(problem.width)))
            expected_tail = sum(weight for score, weight in score_histogram.items() if score >= observed)
            assert result["favorable_labelled_permutations"] == expected_tail
            zero = monte_carlo_test(problem, statistic, 0, seed=7)
            assert zero["p_value"]["text"] == "1"
            first = monte_carlo_test(problem, statistic, 39, seed=13)
            assert first == monte_carlo_test(problem, statistic, 39, seed=13)
            assert first["p_value"]["numerator"] > 0
            counts["scan_and_monte_carlo_configurations"] += 1
    # Exact exchangeable-rank audit for fixed-B Monte Carlo at B=2.
    for scores in [(0,), (0, 1), (0, 0, 1), (0, 1, 2), (0, 0, 1, 2)]:
        p_histogram = Counter()
        for labels in product(range(len(scores)), repeat=3):
            observed, first, second = (scores[j] for j in labels)
            p = Fraction(1 + int(first >= observed) + int(second >= observed), 3)
            p_histogram[p] += 1
        for p in p_histogram:
            rejection_count = sum(weight for q, weight in p_histogram.items() if q <= p)
            assert Fraction(rejection_count, len(scores) ** 3) <= p
            counts["fixed_B_rank_thresholds"] += 1
    # Perfectly correlated leaves: rowwise shuffling manufactures false precision.
    dependent = build_problem(["HD"] * 8)
    statistic = make_statistic(dependent)
    test = exact_test(dependent, statistic)
    assert test["tail_probability"]["text"] == "1/2"
    assert Fraction(1, 2 ** 8) != Fraction(1, 2)
    counts["dependence_counterexamples"] += 1
    # A known heterogeneous ancestor is neutral but not unstratified-exchangeable.
    root = "HDXXXXXXX"
    unstratified = build_problem([root, root])
    stratified = build_problem([root, root], list(root))
    assert exact_test(unstratified, make_statistic(unstratified))["tail_probability"]["text"] == "1/9"
    assert exact_test(stratified, make_statistic(stratified))["tail_probability"]["text"] == "1"
    counts["fixed_root_stratification_examples"] += 1
    try:
        exact_distribution(build_problem(["HDX", "XHD"]), max_states=1)
    except StateLimitExceeded:
        counts["explicit_budget_failure"] += 1
    else:
        raise AssertionError("state budget must fail rather than return a truncated p-value")
    for action in [lambda: build_problem(["HD", "H"]),
                   lambda: build_problem(["HD"], [0]),
                   lambda: make_statistic(build_problem(["HD", "HD"]), "count", [[0], [1]]),
                   lambda: make_statistic(build_problem(["HD"]), "scan", [[0]], 2)]:
        try:
            action()
        except ValueError:
            counts["input_validation_cases"] += 1
        else:
            raise AssertionError("invalid input accepted")
    print(json.dumps({"status": "passed", "checks": dict(sorted(counts.items())),
                      "lean_compiled": False, "unrestricted_proof_claimed_by_checks": False}, indent=2))


if __name__ == "__main__":
    main()
