#!/usr/bin/env python3
"""Exact independent enumeration and rational finite-law checks; no Lean compilation."""
from fractions import Fraction as F
from itertools import product, combinations
from pathlib import Path
import json
import random
import time

from extract_branches import (BASES, SCORE, extract, score_totals, good_anchors,
                              adversarial_column, quartet_inverse, fit_tree)


def brute_complete(rest, threshold):
    n = len(rest)
    for z in product(BASES, repeat=n):
        if not any(all(a == b or rest[a][b] + SCORE[z[a], z[b]] >= threshold
                       for b in range(n)) for a in range(n)):
            return False
    return True


def graph_checks():
    checked = 0
    for n in range(2, 6):
        pairs = list(combinations(range(n), 2))
        for bits in product((False, True), repeat=len(pairs)):
            rest = [[0] * n for _ in range(n)]
            for (a, b), bad in zip(pairs, bits):
                rest[a][b] = rest[b][a] = 125 if bad else 126
            safe = bool(good_anchors(rest, 126))
            if safe:
                assert any(all(a == b or rest[a][b] >= 126 for b in range(n)) for a in range(n))
            else:
                z = adversarial_column(rest, 1)
                assert not any(all(a == b or rest[a][b] + SCORE[z[a], z[b]] >= 1
                                   for b in range(n)) for a in range(n))
            if n <= 4:
                assert safe == brute_complete(rest, 1)
            checked += 1
    return checked


def boundary_checks():
    rng = random.Random(20261130)
    values = (-300, -125, -1, 0, 124, 125, 126, 225, 400)
    for _ in range(240):
        n, threshold = 4, rng.choice((-17, 0, 1, 32))
        rest = [[0] * n for _ in range(n)]
        for a, b in combinations(range(n), 2):
            rest[a][b] = rest[b][a] = rng.choice(values)
        assert bool(good_anchors(rest, threshold + 125)) == brute_complete(rest, threshold)
    for d in range(1, 5):
        for threshold in (0, 1, 126, 501):
            for offset in (-200, 0, 100, 1000):
                got = extract(["C" * d] * 4, threshold, offset)
                assert bool(got["positions"]) == (threshold + 125 <= offset + 100 * (d - 1))
    return 240 + 4 * 4 * 4


def rational_law_check():
    patterns = list(product(BASES, repeat=2))
    probs = [F(i + 1, 136) for i in range(16)]
    raw = sum(p for z, p in zip(patterns, probs) if z[0] != z[1])
    mass, retained, mismatches = F(0), F(0), F(0)
    ordinary_n, ordinary_m = F(0), F(0)
    for indices in product(range(16), repeat=3):
        columns = [patterns[j] for j in indices]
        p = probs[indices[0]] * probs[indices[1]] * probs[indices[2]]
        rows = ["".join(z[a] for z in columns) for a in range(2)]
        result = extract(rows)
        if not result["accepted"]:
            continue
        mass += p
        retained += p * len(result["positions"])
        mismatches += p * sum(rows[0][i] != rows[1][i] for i in result["positions"])
        ordinary_n += p * 3
        ordinary_m += p * sum(x != y for x, y in zip(*rows))
    assert mass > 0 and retained > 0
    assert mismatches == raw * retained
    assert ordinary_m / ordinary_n != raw
    return {"worlds": 16 ** 3, "raw_mismatch": str(raw),
            "ordinary_selected_mismatch": str(ordinary_m / ordinary_n),
            "corrected_population_ratio": str(mismatches / retained),
            "acceptance_probability": str(mass), "retained_mean_given_acceptance": str(retained / mass)}


def anchor_propensity_counterexample():
    # Even choosing a random successful reference among a fixed quartet is an
    # additional selection weight. This is not a simulation of full Multi-SpaM.
    patterns = [tuple(z) for z in ("CGCC", "CCGC", "CCCG", "CCCC", "GGGG")]
    probs = [F(v, 10) for v in (1, 2, 1, 4, 2)]
    raw = sum(p for z, p in zip(patterns, probs) if z[0] != z[1])
    r0 = m0 = r1 = m1 = F(0)
    for indices in product(range(len(patterns)), repeat=5):
        cols = [patterns[j] for j in indices]
        p = F(1)
        for j in indices:
            p *= probs[j]
        rows = ["".join(z[a] for z in cols) for a in range(4)]
        result = extract(rows)
        k = len(result["positions"])
        m = sum(rows[0][i] != rows[1][i] for i in result["positions"])
        anchors = len(good_anchors(score_totals(rows)))
        r0 += p * k
        m0 += p * m
        r1 += p * anchors * k
        m1 += p * anchors * m
    assert m0 / r0 == raw
    assert m1 / r1 != raw
    return {"worlds": len(patterns) ** 5, "raw_mismatch": str(raw),
            "score_only_corrected_ratio": str(m0 / r0),
            "anchor_weighted_same_filter_ratio": str(m1 / r1),
            "interpretation": "Additional reference-success weighting is not removed by the score-only postfilter."}


def branch_checks():
    rng = random.Random(6)
    for _ in range(100):
        a, b, c, d, e = [F(rng.randrange(1, 21), 20) for _ in range(5)]
        ds = [a + b, a + e + c, a + e + d, b + e + c, b + e + d, c + d]
        assert quartet_inverse(ds) == [a, b, c, d, e]
    lengths = [0.1, 0.2, 0.3, 0.4, 0.05]
    a, b, c, d, e = lengths
    distances = [a + b, a + e + c, a + e + d, b + e + c, b + e + d, c + d]
    pairs = [dict(taxa=list(pair), jc_distance=v, retained_columns=1000)
             for pair, v in zip(combinations("ABCD", 2), distances)]
    edges = [["A", "U"], ["B", "U"], ["C", "V"], ["D", "V"], ["U", "V"]]
    fitted = fit_tree(edges, pairs)
    assert max(abs(a["length"] - b) for a, b in zip(fitted["edges"], lengths)) < 1e-12
    try:
        fit_tree(edges, pairs[:2])
    except ValueError as ex:
        assert "rank" in str(ex)
    else:
        raise AssertionError("Unidentified branch system was not rejected")
    return {"exact_quartets": 100, "full_tree_rank": fitted["design_rank"],
            "full_tree_max_error": max(abs(a["length"] - b) for a, b in zip(fitted["edges"], lengths)),
            "rank_deficiency_rejected": True}


def main():
    start = time.perf_counter()
    report = {"status": "PASS", "graph_configurations": graph_checks(),
              "boundary_and_feasibility_cases": boundary_checks(),
              "finite_iid_law": rational_law_check(),
              "sampling_scope_counterexample": anchor_propensity_counterexample(),
              "branch_reconstruction": branch_checks(),
              "lean_compiled": False}
    report["elapsed_seconds"] = round(time.perf_counter() - start, 3)
    Path(__file__).with_name("verification.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
