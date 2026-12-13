"""Exact synthetic comparisons and fixed-precision evaluation of larger examples."""
from collections import defaultdict
from decimal import Decimal
from fractions import Fraction as F
from itertools import product
from math import isclose, log
from pathlib import Path
import json
import sys


sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "code"))
from model import (decimal_rank_probability, exact_rank_probability, information_gap,
                   match_mass, predict_from_training, score_standard_deviations, score_tables, thresholds)


def main():
    slow, fast, q = F(9, 10), F(3, 5), F(1, 2)
    mean = (slow + fast) / 2
    exact_words = 0
    for n in range(1, 6):
        brute = [defaultdict(lambda: [F(0), F(0)]), defaultdict(lambda: [F(0), F(0)])]
        for bits in product((0, 1), repeat=2*n):
            a, b = sum(bits[:n]), sum(bits[n:])
            mass_null = F(1, 2)**(2*n)
            h = (match_mass(slow, n, a) * match_mass(fast, n, b) +
                 match_mass(fast, n, a) * match_mass(slow, n, b)) / 2
            weights = (match_mass(mean, 2*n, a+b), h)
            for table, alt in zip(brute, weights, strict=True):
                data = table[alt / mass_null]
                data[0] += mass_null
                data[1] += h
            exact_words += 1
        observed = score_tables(n, slow, fast, q)
        assert tuple(brute) == observed
        for table in observed:
            assert sum(x[0] for x in table.values()) == sum(x[1] for x in table.values()) == 1

    pair_distributions = score_tables(2, slow, fast, q)
    truth = F(0)
    comparison = {}
    for method, table in zip(("pooled", "mixture"), pair_distributions, strict=True):
        brute = F(0)
        for (hs, (_, h)), (xs, (x, _)), (ys, (y, _)) in product(table.items(), repeat=3):
            scores = (hs, xs, ys)
            if hs == max(scores):
                brute += h * x * y / scores.count(hs)
        assert brute == exact_rank_probability(table, 2)
        comparison[method] = brute
    assert comparison["mixture"] > comparison["pooled"]
    dpooled, dmixture = thresholds(slow, fast, q)
    assert dmixture > dpooled
    for n in range(1, 11):
        full, marginal = information_gap(n, slow, fast, q)
        deficit = 2*n*dmixture - full
        assert -1e-12 < deficit < log(2)
        assert isclose(marginal, 2*n*dpooled, rel_tol=1e-12)

    training = ((1,)*9 + (0,), (1,)*7 + (0,)*3)
    for size in (1, 2, 10, 100):
        endpoints = predict_from_training(([0] * size, [1] * size), 2)
        margin = F(1, 8 + 2 * size)
        assert endpoints == ((1 + (1 - 2 * margin) ** 2) / 2, (1 + (2 * margin) ** 2) / 2)
    rates = predict_from_training(training, 2)
    assert rates == (F(41, 50), F(29, 50))
    assert rates == predict_from_training(training[::-1], 2)

    slow, fast = F(99, 100), F(51, 100)
    cut_avg, cut_mix = thresholds(slow, fast)
    sd_avg, sd_mix = score_standard_deviations(slow, fast)
    assert sd_avg > 0 and sd_mix > 0
    assert cut_avg < .22 < cut_mix
    decimal_examples = []
    for length in (20, 40, 80, 160):
        distractors = int((Decimal(length) * Decimal("0.22")).exp())
        table_pooled, table_mixture = score_tables(length // 2, slow, fast)
        decimal_examples.append({
            "length": length, "null_windows": distractors,
            "pooled_success": round(float(decimal_rank_probability(table_pooled, distractors)), 8),
            "mixture_success": round(float(decimal_rank_probability(table_mixture, distractors)), 8)
        })
    print(json.dumps({"exact_word_comparisons": exact_words,
                      "exact_two_null_four_symbol_rank": {k: str(v) for k, v in comparison.items()},
                      "information_identity_checks": 10,
                      "twofold_time_forecast": [str(p) for p in rates],
                      "stronger_contrast_thresholds": [cut_avg, cut_mix],
                      "stronger_contrast_score_standard_deviations": [sd_avg, sd_mix],
                      "finite_rank_probability_100_digit_working_precision": decimal_examples},
                     indent=2))


if __name__ == "__main__":
    main()
