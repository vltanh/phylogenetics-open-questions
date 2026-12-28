#!/usr/bin/env python3
"""Independent exact binomial expectation and anomalous-quartet checks."""
from fractions import Fraction as F
from math import comb
from pathlib import Path
import json
from infer import transformed_table, exact_infer


def main():
    checks = 0
    for m in range(2, 21):
        for p in [F(1, 9), F(1, 3), F(2, 5), F(4, 5)]:
            expected = F()
            for k in range(m + 1):
                probability = comb(m, k) * p ** k * (1 - p) ** (m - k)
                unbiased = 9 * F(k * (k - 1), m * (m - 1)) - 6 * F(k, m) + 1
                integer = 3 * k * k - (2 * m + 1) * k
                assert unbiased == 3 * F(integer, m * (m - 1)) + 1
                expected += probability * unbiased
            assert expected == (3 * p - 1) ** 2
            checks += 1
    example = json.loads(Path(__file__).with_name("anomalous_example.json").read_text())
    labels, weights = transformed_table(example, "plugin")
    result = exact_infer(labels, weights)
    assert result["splits_shared_by_all_optima"] == [["a", "b"]]
    assert result["optimal_trees"] == 1
    print(json.dumps({"exact_binomial_expectations": checks,
                      "anomalous_plugin_split": ["a", "b"], "all_checks_passed": True}))


if __name__ == "__main__":
    main()
