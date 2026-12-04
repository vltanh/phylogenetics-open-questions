#!/usr/bin/env python3
"""Compute and verify repeat-character quartet weights on abstract states."""
import argparse
from fractions import Fraction as F
from itertools import combinations, product
import json
from math import prod
from pathlib import Path


SPLITS = ((0, 1, 2, 3), (0, 2, 1, 3), (0, 3, 1, 2))


def transition(pi, retention, parent, child):
    return retention * int(parent == child) + (1 - retention) * pi[child]


def pattern_probability(pi, u, v, split, pattern):
    """Enumerate the two internal states for one quartet pattern."""
    a, b, c, d = (pattern[i] for i in split)
    return sum(pi[h] * transition(pi, v, h, k)
               * transition(pi, u, h, a) * transition(pi, u, h, b)
               * transition(pi, u, k, c) * transition(pi, u, k, d)
               for h, k in product(range(len(pi)), repeat=2))


def split_evidence(p, q, u, v):
    """Return mismatching and matching likelihoods for a two--two pattern."""
    r, s = p * q, p + q
    wrong = r * (1 - u) ** 2 * (r * (1 + u) ** 2 + v * u ** 2 * (s - 4 * r))
    gap = (1 - v) * r * u ** 2 * (s + (1 - s) * u ** 2)
    return wrong, wrong + gap


def split_votes(characters):
    """Exact likelihood ratios relative to the product of baseline terms.

    Each character is (stationary masses, pendant retention, internal
    retention, four tip states). Only binary characters are accepted.
    Taking logs of the output gives the additive quartet scores.
    """
    scores = [F(1)] * 3
    for pi, u, v, pattern in characters:
        if len(pi) != 2 or sum(pi) != 1 or min(pi) <= 0 or not 0 < u < 1 or not 0 < v < 1:
            raise ValueError("Expected positive binary masses and retentions in (0,1)")
        if len(pattern) != 4 or any(value not in (0, 1) for value in pattern):
            raise ValueError("Expected four binary tip states")
        if sum(pattern) != 2:
            continue
        wrong, match = split_evidence(*pi, u, v)
        for i, (a, b, _, _) in enumerate(SPLITS):
            if pattern[a] == pattern[b]:
                scores[i] *= match / wrong
                break
    return scores


def verify_general_formula():
    tables = [
        (F(1, 2), F(1, 2)),
        (F(1, 1000), F(999, 1000)),
        (F(1, 4), F(3, 4)),
        (F(1, 8), F(1, 4), F(5, 8)),
        (F(1, 7), F(2, 7), F(4, 7)),
        (F(1, 10), F(1, 5), F(3, 10), F(2, 5)),
        (F(1, 4),) * 4,
    ]
    grid = [F(i, 11) for i in (1, 3, 5, 7, 9, 10)]
    cases = 0
    for pi, u, v in product(tables, grid, grid):
        for i, j in combinations(range(len(pi)), 2):
            wrong, match = split_evidence(pi[i], pi[j], u, v)
            assert match > wrong > 0
            actual = [pattern_probability(pi, u, v, split, (i, i, j, j)) for split in SPLITS]
            assert actual == [match, wrong, wrong]
            cases += 1
    return cases


def verify_binary():
    tables = [(F(i, 7), F(7 - i, 7)) for i in (1, 2, 3, 4)]
    grid = [F(i, 9) for i in (1, 2, 5, 7, 8)]
    patterns = list(product(range(2), repeat=4))
    cases = 0
    for pi, u, v in product(tables, grid, grid):
        laws = [tuple(pattern_probability(pi, u, v, split, pattern) for pattern in patterns)
                for split in SPLITS]
        assert all(sum(law) == 1 for law in laws)
        retained = [sum(value for pattern, value in zip(patterns, law, strict=True) if sum(pattern) == 2)
                    for law in laws]
        assert len(set(retained)) == 1
        for left, right in combinations(laws, 2):
            distance = sum(abs(p - q) for p, q in zip(left, right, strict=True)) / 2
            assert distance == 2 * pi[0] * pi[1] * u ** 2 * (1 - v)
        observations = [(pi, u, v, pattern) for pattern in patterns if sum(pattern) <= 2]
        observations.extend([(pi, u, v, (0, 1, 0, 1)), (pi, v, u, (0, 1, 1, 0))])
        tally = split_votes(observations)
        likelihoods = [prod(pattern_probability(dist, x, y, split, pattern)
                            for dist, x, y, pattern in observations)
                       for split in SPLITS]
        assert [x / likelihoods[0] for x in likelihoods] == [x / tally[0] for x in tally]
        cases += 1
    return cases


def ratio(p, u, v):
    wrong, match = split_evidence(p, 1 - p, u, v)
    return match / wrong


def rate_order_checks():
    symmetric = 0
    tv_max = 0
    grid = (F(1, 10), F(1, 3), F(1, 2), F(3, 5), F(3, 4), F(9, 10))
    for a, b in product(range(1, 6), repeat=2):
        values = [ratio(F(1, 2), x ** a, x ** b) for x in grid]
        assert all(x < y for x, y in zip(values, values[1:]))
        symmetric += len(grid) - 1
    for a in range(1, 11):
        v_star = F(2 * a, 2 * a + 1)
        oracle = v_star ** (2 * a) * (1 - v_star)
        for v in grid:
            tv_max += 1
            assert v ** (2 * a) * (1 - v) <= oracle
    return symmetric, tv_max


def threshold_polynomial(u):
    return u ** 4 + 3 * u ** 2 + 7 * u - 3


def threshold_value(u):
    return (1 - 2 * u) / (4 * (1 - 2 * u) + 1 + u ** -2 + 2 * u ** -3)


def verify_skew():
    left, right = F(3679349788, 10 ** 10), F(3679349790, 10 ** 10)
    assert threshold_polynomial(left) < 0 < threshold_polynomial(right)
    # Separate interval bounds on numerator and denominator at the root.
    lower = (1 - 2 * right) / (4 * (1 - 2 * left) + 1 + left ** -2 + 2 * left ** -3)
    upper = (1 - 2 * left) / (4 * (1 - 2 * right) + 1 + right ** -2 + 2 * right ** -3)
    assert F(5325606, 10 ** 9) < lower < upper < F(5325610, 10 ** 9)
    p = F(1, 1000)
    first, second, third = [ratio(p, u, u) for u in (F(1, 3), F(1, 4), F(1, 20))]
    assert first == F(1385989, 260989) < second == F(602741, 102741)
    assert third == F(36646031, 11646031) < first
    checks = 0
    for p in (F(1, 1000), F(1, 100), F(1, 20), F(1, 4), F(1, 2)):
        r = p * (1 - p)
        for k in range(1, 100):
            u = F(k, 200)
            dh = (1 - 4 * r) * (1 - 2 * u) - r * (1 + u ** -2 + 2 * u ** -3)
            assert (dh <= 0) == (r >= threshold_value(u))
            if r >= upper:
                assert dh < 0
            checks += 1
    return checks, [str(first), str(second), str(third)]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="refresh results.json")
    args = parser.parse_args()
    symmetric, tv_max = rate_order_checks()
    skew_checks, skew_example = verify_skew()
    result = {
        "two_state_or_multi_state_split_checks": verify_general_formula(),
        "full_binary_model_checks": verify_binary(),
        "symmetric_rate_order_checks": symmetric,
        "tv_maximum_checks": tv_max,
        "skew_threshold_sign_checks": skew_checks,
        "skew_example_likelihood_ratios": skew_example,
    }
    output = json.dumps(result, indent=2) + "\n"
    result_path = Path(__file__).with_name("results.json")
    if args.write:
        result_path.write_text(output)
    else:
        assert result_path.read_text() == output
    print(output, end="")


if __name__ == "__main__":
    main()
