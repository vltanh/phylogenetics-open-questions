#!/usr/bin/env python3
"""Exact checks of parsing, frozen validation, and literal finite sampling laws.

These tests exercise the implementation and enumerate small probability models;
they are not a replacement for the arbitrary-size mathematical proof draft.
"""
from __future__ import annotations

from collections import defaultdict
from fractions import Fraction as Q
from itertools import product
import io
import json
from pathlib import Path

from converge import (STRATA, Controller, batch_size, columns, descriptive, efa,
                      epoch_budget, fasta, rational)


def rejected(f, *args):
    try:
        f(*args)
    except (ValueError, RuntimeError):
        return
    raise AssertionError("malformed input was accepted")


def parser_checks():
    reference = {"first": "AA", "second": "AA"}
    diagonal = {"first": "AA", "second": "AA"}
    shifted = {"second": "-AA", "first": "AA-"}
    a = columns(diagonal, reference)
    b = columns(shifted, reference)
    assert a == frozenset({(1, 1), (2, 2)})
    assert b == frozenset({(1, 0), (2, 1), (0, 2)})
    assert not a & b  # repeated letters never identify different residues
    assert columns(dict(reversed(list(shifted.items()))), reference) == b
    assert columns(fasta([">first", "aa.", ">second", ".aa"]), reference) == b
    text = "<same\n>first\nAA\n>second\nAA\n<same\n>second\n-AA\n>first\nAA-\n"
    parsed = list(efa(io.StringIO(text)))
    assert len(parsed) == 2 and parsed[0][0] == parsed[1][0]
    assert [columns(r, reference) for _, r in parsed] == [a, b]
    assert descriptive([a, a])["n2_exactly_twice"] == 2
    assert descriptive([a, a, a])["n2_exactly_twice"] == 0
    rejected(columns, {"first": "AA-", "second": "AA-"}, reference)
    rejected(columns, {"first": "AB", "second": "AA"}, reference)
    rejected(columns, {"first": "AA", "second": "A-A"}, reference)
    rejected(columns, {"first": "AA", "third": "AA"}, reference)
    rejected(fasta, [">x", "AA", ">x", "AA"])
    rejected(fasta, [">x", "A1"])
    rejected(lambda: list(efa(io.StringIO(">x\nAA\n"))))
    assert rational("0.1") == Q(1, 10)
    return {"valid_position_examples": 3, "malformed_cases": 7,
            "duplicate_sample_labels_preserved": True}


def controller_checks():
    a, b = frozenset({(1, 1)}), frozenset({(1, 0), (0, 1)})
    c = Controller(Q(1, 2), Q(1, 2), set(a))
    assert c.plan()["per_stratum"] == 2
    rejected(c.observe, {s: [a] for s in STRATA})
    rejected(c.observe, {s: [a, a] for s in STRATA[:-1]})
    first = c.observe({s: [b, b] for s in STRATA})
    assert not first["accepted"]
    assert set(first["replicates_with_unseen_columns"].values()) == {2}
    assert first["seen_before"] == 1 and first["seen_after"] == 3
    assert c.plan()["per_stratum"] == 4
    second = c.observe({s: [b] * 4 for s in STRATA})
    assert second["accepted"] and c.certified
    rejected(c.observe, {s: [b] * 4 for s in STRATA})
    d = Controller(Q(1, 2), Q(1, 2), set(a))
    batches = {s: [a, a] for s in STRATA}
    batches[STRATA[-1]][-1] = b
    assert not d.observe(batches)["accepted"]
    tested = 0
    for epsilon, delta in product((Q(1, 10), Q(1, 5), Q(1, 2), Q(9, 10)), repeat=2):
        spent = Q(0)
        for j in range(1, 21):
            alpha = epoch_budget(delta, j)
            n = batch_size(epsilon, alpha)
            assert (1 - epsilon) ** n <= alpha < (1 - epsilon) ** (n - 1)
            spent += alpha
            assert spent == delta * j / (j + 1) < delta
            tested += 1
    return {"exact_batch_sizes_and_telescoping_checks": tested,
            "frozen_batch_and_single_bad_stratum": True}


def finite_product_checks():
    # Each seed yields a correlated four-stratum bundle of finite column sets.
    # This covers arbitrary within-replicate and within-bundle dependence.
    models = [
        ((frozenset({0}),) * 4, (frozenset({1, 2}),) * 4),
        ((frozenset({0, 1}), frozenset(), frozenset({2}), frozenset({0})),
         (frozenset({0}), frozenset({1, 2}), frozenset({2}), frozenset())),
        tuple(tuple(frozenset({(seed + h) % 3}) for h in range(4))
              for seed in range(3)),
    ]
    instances = 0
    for output in models:
        b = len(output)
        for mask in range(8):
            seen = frozenset(c for c in range(3) if mask & (1 << c))
            risks = [Q(sum(not output[s][h] <= seen for s in range(b)), b)
                     for h in range(4)]
            qany = Q(sum(any(not c <= seen for c in output[s])
                         for s in range(b)), b)
            for m in range(5):
                passes = sum(all(all(c <= seen for c in output[s]) for s in draws)
                             for draws in product(range(b), repeat=m))
                exact = Q(passes, b**m)
                assert exact == (1 - qany) ** m
                for q in risks:
                    assert exact <= (1 - q) ** m
                for epsilon in (Q(1, 4), Q(1, 2), Q(3, 4)):
                    if any(q > epsilon for q in risks):
                        assert exact <= (1 - epsilon) ** m
                    if qany > epsilon:
                        assert exact <= (1 - epsilon) ** m
                instances += 1
    # Literal four independent scalar draws are uniform on the seed-vector space.
    vectors = list(product(range(3), repeat=4))
    assert len(vectors) == 3**4
    for h in range(4):
        for s in range(3):
            assert Q(sum(v[h] == s for v in vectors), len(vectors)) == Q(1, 3)
    # A strictly stronger joint-null case: each guide has risk 1/3 < 1/2,
    # while an independently seeded four-guide cycle has risk 65/81 > 1/2.
    # The actual all-guide test rejects this null with its claimed calibration.
    joint_bad = lambda v: any(s == 0 for s in v)
    joint_risk = Q(sum(joint_bad(v) for v in vectors), len(vectors))
    assert joint_risk == Q(65, 81) > Q(1, 2)
    assert all(Q(sum(v[h] == 0 for v in vectors), len(vectors)) == Q(1, 3)
               for h in range(4))
    for m in range(3):
        pass_count = sum(not any(joint_bad(v) for v in batch)
                         for batch in product(vectors, repeat=m))
        assert Q(pass_count, len(vectors)**m) == (1 - joint_risk)**m <= Q(1, 2)**m
    return {"enumerated_frozen_models": instances,
            "independent_scalar_seed_vectors": len(vectors),
            "joint_unsafe_with_all_marginals_safe": {"marginal_risk": "1/3",
                "joint_risk": str(joint_risk), "epsilon": "1/2"}}


def adaptive_checks():
    # Exact finite dynamic program over every seed tape for a two-column model.
    # Histories with the same seen set are combined; no Monte Carlo is used.
    output = (frozenset(), frozenset({0}), frozenset({1}))
    epsilon, delta = Q(1, 4), Q(1, 2)
    states = {frozenset(): Q(1)}
    accepted_bad = Q(0)
    accepted_good = Q(0)
    peak_states = 1
    for epoch in range(1, 5):
        n = batch_size(epsilon, epoch_budget(delta, epoch))
        # This generic formal seed has four identical guide outputs; dependence
        # within a bundle is allowed. Independent coordinates are checked above.
        next_states = defaultdict(Q)
        for seen, mass in states.items():
            q = Q(sum(not cols <= seen for cols in output), len(output))
            # DP tracks union plus whether ANY output is outside frozen seen.
            distribution = {(seen, False): Q(1)}
            for _ in range(n):
                updated = defaultdict(Q)
                for (newseen, discovered), p in distribution.items():
                    for cols in output:
                        updated[(newseen | cols, discovered or not cols <= seen)] += p / 3
                distribution = updated
            for (newseen, discovered), p in distribution.items():
                if discovered:
                    assert len(newseen) > len(seen)
                    next_states[newseen] += mass * p
                elif q > epsilon:
                    accepted_bad += mass * p
                else:
                    accepted_good += mass * p
        states = dict(next_states)
        peak_states = max(peak_states, len(states))
        assert accepted_bad <= delta * epoch / (epoch + 1)
        assert sum(states.values(), Q(0)) + accepted_bad + accepted_good == 1
    assert not states  # at most two failed epochs on a two-column universe
    assert accepted_bad <= delta
    return {"exact_false_acceptance_probability": str(accepted_bad),
            "delta": str(delta), "peak_merged_history_states": peak_states,
            "finite_termination": True}


def main():
    report = {"status": "passed", "arithmetic": "exact Python Fraction",
              "parser": parser_checks(), "controller": controller_checks(),
              "finite_probability": finite_product_checks(),
              "adaptive": adaptive_checks(), "lean_compiled": False}
    target = Path(__file__).with_name("verification.json")
    target.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
