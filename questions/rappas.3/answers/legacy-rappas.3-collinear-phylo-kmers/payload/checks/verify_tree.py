#!/usr/bin/env python3
"""Independent exact checks of the literal joint tree and finite risks.

No simulation, floating-point probabilities, Lean compilation or kernel claims.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import prod
from pathlib import Path
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
from tree_model import (DNA, B, X, Y, BUDGET, BETA, kernel, double_kernel,
                        reference_mass, posterior, joint, profile, database,
                        marker_pair_likelihoods, bayes_error, full_profile_likelihoods)


def main():
    for a in DNA:
        assert sum(kernel(a, b) for b in DNA) == 1
        for b in DNA:
            assert sum(kernel(a, x) * kernel(x, b) for x in DNA) == double_kernel(a, b)

    # Marginalize the actual seven-edge joint distribution, independently of
    # the posterior formulas, for every possible observed reference column.
    joint_terms = 0
    for a, b, c in product(DNA, repeat=3):
        marginals = [[F(0)] * 4 for _ in range(4)]
        total = F(0)
        for z, u, v, x, y in product(DNA, repeat=5):
            mass = joint(a, b, c, z, u, v, x, y)
            total += mass
            for target, state in zip(marginals, (u, v, x, y), strict=True):
                target[state] += mass
            joint_terms += 1
        assert total == reference_mass(a, b, c) > 0
        for values, leaf, branch in zip(marginals, (False, False, True, True),
                                        (False, True, False, True), strict=True):
            expected = posterior(leaf, b, a, c) if branch else posterior(leaf, a, b, c)
            assert tuple(x / total for x in values) == expected
            assert sum(expected) == 1 and all(x > 0 for x in expected)

    expected_rows = {
        (False, B): (85, 7, 7, 7, 106), (False, X): (45, 9, 6, 6, 66),
        (False, Y): (17, 35, 7, 7, 66), (True, B): (223, 67, 67, 67, 424),
        (True, X): (123, 51, 45, 45, 264), (True, Y): (67, 103, 47, 47, 264),
    }
    for (leaf, column), row in expected_rows.items():
        assert posterior(leaf, *column) == tuple(F(x, row[-1]) for x in row[:-1])

    comparisons = 0
    window_multisets = 0
    for k in range(1, 5):
        for m in (1, 2):
            for leaf in (False, True):
                left, right = profile(k, m, leaf, False), profile(k, m, leaf, True)
                assert len(left) == (2 * m + 1) * k - 1
                assert Counter(left[j:j + k] for j in range(2 * m * k)) == \
                    Counter(right[j:j + k] for j in range(2 * m * k))
                window_multisets += 1
            left, right = database(k, m, False), database(k, m, True)
            assert left == right
            comparisons += len(left)

    px, py = posterior(True, *X), posterior(True, *Y)
    assert sum(BUDGET) == F(32, 33)
    assert all(px[a] * py[a] <= BUDGET[a] ** 2 for a in DNA)
    pairs = marker_pair_likelihoods()
    assert sum(p for p, q in pairs) == sum(q for p, q in pairs) == 1
    assert bayes_error(1) == F(1401, 3872) < F(1, 2)

    risks = {}
    for m in range(4):
        risk = bayes_error(m)
        assert risk <= BETA ** m / 2
        risks[str(m)] = {"exact_error": str(risk), "rational_bound": str(BETA ** m / 2)}

    # A full five-base read has three common B sites. Enumerate every read and
    # check literal full-profile risk, not just the marker-only reduction.
    k, m = 2, 1
    full_p = full_q = common_risk = F(0)
    for read in product(DNA, repeat=5):
        p, q = full_profile_likelihoods(read, k, m)
        full_p += p
        full_q += q
        common_risk += min(p, q) / 2
    assert full_p == full_q == 1 and common_risk == F(1401, 3872)

    output = {
        "status": "passed exact finite checks; general statements proved in the paper/source draft",
        "joint_tree_terms": joint_terms,
        "reference_patterns": 64,
        "posterior_rows_checked": 256,
        "window_multisets_checked": window_multisets,
        "complete_word_scores_compared": comparisons,
        "full_five_base_reads_checked": 4 ** 5,
        "one_pair_error": str(common_risk),
        "constant_tie_error": "1/2",
        "finite_risks": risks,
        "lean_compilation": "not run",
    }
    path = ROOT / "continuation" / "tree_verification.json"
    path.parent.mkdir(exist_ok=True)
    path.write_text(json.dumps(output, indent=2) + "\n")
    print(json.dumps(output, indent=2))


if __name__ == "__main__":
    main()
