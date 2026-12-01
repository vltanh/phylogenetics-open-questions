#!/usr/bin/env python3
"""Independent exact finite checks; these supplement, not replace, the proofs."""
from fractions import Fraction as Q
from itertools import product, combinations
from pathlib import Path
import json
from cross_block import aggregate, expanded_mean, inverse_clone_mean, mean, median, raw_clone_mean


def check():
    counts = {"binary_medians": 0, "imbalance_profiles": 0,
              "duplicate_matrices": 0, "clone_weight_laws": 0, "input_rejections": 0}
    for p in range(41):
        for n in range(41):
            if p + n:
                actual = median([Q(-1)] * n + [Q(1)] * p)
                expected = -1 if p < n else 1 if p > n else 0
                assert actual == expected
                counts["binary_medians"] += 1
    for a in range(1, 33):
        for b in range(1, 33):
            # Generate literal unordered taxon pairs instead of substituting counts.
            scores = [Q(1 if (i < a) == (j < a) else -1)
                      for i, j in combinations(range(a + b), 2)]
            condition = (a - b) ** 2 < a + b
            assert (mean(scores) < 0) == condition
            assert (median(scores) < 0) == condition
            assert 2 * sum(scores) == (a - b) ** 2 - a - b
            cross = [Q(-1) for _ in range(a) for _ in range(b)]
            assert mean(cross) == median(cross) == -1
            counts["imbalance_profiles"] += 1
    for a, b in [(1, 1), (1, 2), (2, 1), (2, 2), (2, 3), (3, 2)]:
        for flat in product([-1, 0, 1], repeat=a*b):
            matrix = [[Q(flat[i*b+j]) for j in range(b)] for i in range(a)]
            base = mean(list(map(Q, flat)))
            stable = True
            for i in range(a):
                m = [1 + (k == i) for k in range(a)]
                stable &= expanded_mean(matrix, m, [1]*b) == base
            for j in range(b):
                n = [1 + (l == j) for l in range(b)]
                stable &= expanded_mean(matrix, [1]*a, n) == base
            for i in range(a):
                for j in range(b):
                    m = [1 + (k == i) for k in range(a)]
                    n = [1 + (l == j) for l in range(b)]
                    actual = expanded_mean(matrix, m, n)
                    T = sum(map(sum, matrix), Q())
                    R = sum(matrix[i], Q())
                    C = sum((matrix[k][j] for k in range(a)), Q())
                    assert actual == (T + R + C + matrix[i][j]) / ((a+1)*(b+1))
                    stable &= actual == base
            assert stable == (len(set(flat)) == 1)
            counts["duplicate_matrices"] += 1
            # All small independently varying class multiplicities.
            if a <= 2 and b <= 2:
                for weights in product([1, 2, 3], repeat=a+b):
                    m, n = weights[:a], weights[a:]
                    assert raw_clone_mean(matrix, m, n) == expanded_mean(matrix, m, n)
                    assert inverse_clone_mean(matrix, m, n) == base
                    counts["clone_weight_laws"] += 1
    # The joint test is essential: all individual row/column tests pass this matrix.
    checker = [[Q(1), Q(-1)], [Q(-1), Q(1)]]
    assert expanded_mean(checker, [2, 1], [1, 1]) == 0
    assert expanded_mean(checker, [1, 1], [2, 1]) == 0
    assert expanded_mean(checker, [2, 1], [2, 1]) == Q(1, 9)
    # An asymmetric rational instance, beyond the enumerated alphabet and shapes.
    large = [[Q((7*i+3*j) % 11 - 5, 5) for j in range(5)] for i in range(4)]
    assert inverse_clone_mean(large, [1, 7, 2, 5], [4, 1, 3, 2, 6]) == mean(sum(large, []))
    counts["clone_weight_laws"] += 1
    example = json.loads((Path(__file__).parent.parent / "examples" / "profiles.json").read_text())
    result = aggregate(example)
    assert result["selected_pair_count"] == 6
    assert result["ignored_within_pair_count"] == 2
    assert result["sites"][0]["cross_mean"] == "-1/3"
    assert result["sites"][0]["cross_median"] == "-1"
    assert result["sites"][0]["class_mean"] == "0"
    # Within-block scores are irrelevant, even after changing every supplied one.
    changed = json.loads(json.dumps(example))
    for e in changed["pair_profiles"]:
        if e["left"].startswith("A") == e["right"].startswith("A"):
            e["scores"] = ["-1", "1/3", "0"]
    assert aggregate(changed) == result
    bad = json.loads(json.dumps(example))
    bad["pair_profiles"] = [e for e in bad["pair_profiles"]
                            if not {e["left"], e["right"]} == {"A1", "B1"}]
    for obj in [bad, dict(example, blocks={"A": ["A1"], "B": ["A1"]})]:
        try:
            aggregate(obj)
        except ValueError:
            counts["input_rejections"] += 1
        else:
            raise AssertionError("Expected invalid input rejection")
    bad = json.loads(json.dumps(example))
    bad["pair_profiles"][0]["scores"][0] = "0"
    try:
        aggregate(bad)
    except ValueError:
        counts["input_rejections"] += 1
    else:
        raise AssertionError("Score-clone inconsistency should be rejected")
    return counts


if __name__ == "__main__":
    print(json.dumps(check(), indent=2))
