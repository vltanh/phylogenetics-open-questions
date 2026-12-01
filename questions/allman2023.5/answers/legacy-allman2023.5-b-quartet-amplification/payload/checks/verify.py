#!/usr/bin/env python3
"""Independent exact finite checks; these do not replace the uniform proof."""

import json
from itertools import combinations, product
from math import comb
from pathlib import Path
from random import Random

from closure import b_closure, synchronous_closure, envelope, caterpillar_cherries


def validate(taxa, seeds, table=caterpillar_cherries, compare=True):
    result, stats = b_closure(seeds, table)
    s = len(seeds)
    assert len(result) <= min(comb(len(taxa), 4), comb(s + 3, 4))
    assert stats["active_taxa"] <= 4 * s
    assert stats["scans"] <= 16 * s * comb(s + 3, 4)
    blocks, merges = envelope(seeds)
    assert sum(w for _, w in blocks) == s
    assert all(len(a) <= w + 3 for a, w in blocks)
    assert all(len(a & b) <= 2 for (a, _), (b, _) in combinations(blocks, 2))
    shell = {q for a, _ in blocks for q in combinations(sorted(a), 4)}
    assert result <= shell
    assert len(shell) <= comb(s + 3, 4)
    assert merges <= max(0, s - 1)
    if compare:
        reference, rounds = synchronous_closure(taxa, seeds, table)
        assert result == reference
    return result, stats


def main():
    counts = {}
    taxa = range(5)
    qs = tuple(combinations(taxa, 4))
    count = 0
    for codes in product(range(4), repeat=len(qs)):
        seeds = {q for q, code in zip(qs, codes) if code == 0}
        table = {}
        for q, code in zip(qs, codes):
            p = frozenset((q[0], q[(code - 1) % 3 + 1]))
            table[q] = frozenset((p, frozenset(q) - p))
        validate(taxa, seeds, table.__getitem__)
        count += 1
    counts["all_five_taxon_label_tables"] = count

    taxa = range(6)
    qs = tuple(combinations(taxa, 4))
    minima = None
    for mask in range(1 << len(qs)):
        seeds = {q for i, q in enumerate(qs) if mask >> i & 1}
        result, _ = validate(taxa, seeds)
        if len(result) == len(qs):
            minima = len(seeds) if minima is None else min(minima, len(seeds))
    assert minima == 3
    counts["six_taxon_caterpillar_seed_families"] = 1 << len(qs)
    counts["six_taxon_minimum_collapse_seeds"] = minima

    rng = Random(20261129)
    random_count = 0
    for n in (7, 8, 9):
        taxa = range(n)
        qs = tuple(combinations(taxa, 4))
        for _ in range(120):
            seeds = set(rng.sample(qs, rng.randrange(min(10, len(qs)) + 1)))
            table = {}
            for q in qs:
                p = frozenset((q[0], q[rng.randrange(1, 4)]))
                table[q] = frozenset((p, frozenset(q) - p))
            validate(taxa, seeds, table.__getitem__)
            random_count += 1
    counts["larger_arbitrary_label_tables"] = random_count

    fan_rows = []
    for n in range(4, 17):
        anchors = {0, 1, n - 1}
        seeds = {tuple(sorted(anchors | {x})) for x in set(range(n)) - anchors}
        result, stats = validate(range(n), seeds)
        _, rounds = synchronous_closure(range(n), seeds)
        assert len(seeds) == n - 3
        assert len(result) == comb(n, 4)
        assert rounds <= 3
        fan_rows.append({"n": n, "seeds": len(seeds), "closure": len(result),
                         "synchronous_rounds": rounds, **stats})
    counts["fan_sharpness_instances"] = len(fan_rows)

    # Uniform one-error theorem: finite independent implementation checks.
    # The true two-polytomy tree has all B quartets except the 2+2 quartets.
    # A 2+2 seed propagates by same-side pair replacements.
    two_blob_rows = []
    for left, right in product(range(2, 7), repeat=2):
        n = left + right
        L = set(range(left))
        qs = tuple(combinations(range(n), 4))
        true_B = {q for q in qs if len(set(q) & L) != 2}
        false_seed = (0, 1, left, left + 1)
        seeds = true_B | {false_seed}
        result, stats = validate(range(n), seeds)
        assert len(result) == comb(n, 4)
        assert len(result - true_B) == comb(left, 2) * comb(right, 2)
        two_blob_rows.append({"left": left, "right": right,
                              "false_seeds": 1,
                              "false_output_quartets": len(result - true_B),
                              "new_false_quartets": len(result - true_B) - 1})
    counts["one_error_examples"] = len(two_blob_rows)

    output = {
        "status": "passed",
        "counts": counts,
        "fan_instances": fan_rows,
        "one_error_instances": two_blob_rows,
        "lean_status": "source-reviewed draft; compilation not requested or performed",
    }
    Path(__file__).with_name("results.json").write_text(json.dumps(output, indent=2) + "\n")
    print(json.dumps({"status": output["status"], "counts": counts}, indent=2))


if __name__ == "__main__":
    main()
