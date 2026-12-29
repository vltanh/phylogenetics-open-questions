#!/usr/bin/env python3
"""Independent finite checks of the identities, reduction, and exact scalar solver.

These checks are not a substitute for the universal proofs in the manuscript.
"""
import itertools
import json
import random
from fractions import Fraction as Q
from pathlib import Path

from solver import (connected_bins, graph_features, greedy_star, optimal_scalar_star,
                    optimal_vector_star, paired_counts, potential, rational_vectors,
                    scatter, split_gain, star_gain)


def run():
    counts = {"split_identities": 0, "graph_subsets": 0, "scalar_optima": 0,
              "sequence_orders": 0, "count_embeddings": 0}
    rng = random.Random(20261129)
    for _ in range(120):
        n, d = rng.randrange(2, 10), rng.randrange(1, 5)
        x = [tuple(Q(rng.randrange(-9, 10), rng.randrange(1, 5)) for _ in range(d))
             for _ in range(n)]
        m = rng.randrange(1, n)
        a, b = tuple(range(m)), tuple(range(m, n))
        assert split_gain(x, a, b) == potential(x, a) + potential(x, b) - potential(x, a + b)
        counts["split_identities"] += 1

    # Exhaust every graph up to four vertices; sample all larger small sizes.
    for n in range(1, 7):
        universe = tuple(itertools.combinations(range(n), 2))
        masks = range(1 << len(universe)) if n <= 4 else [rng.randrange(1 << len(universe)) for _ in range(20)]
        for mask in masks:
            edges = {e for j, e in enumerate(universe) if mask >> j & 1}
            x = graph_features(n, edges)
            assert len(x[0]) == 2 * n * n and all(v in (0, 1) for row in x for v in row)
            raw = paired_counts(x)
            assert len(raw[0]) == 4 * n * n and all(v in (1, 2) for row in raw for v in row)
            # log2(count) has exact integer coordinates; no floating-point log is used.
            z = [tuple(Q(v - 1) for v in row) for row in raw]
            for r in range(1, n + 1):
                threshold = 2 * n * (n - r) + 2 * (r - 1) - Q(4 * len(edges), n)
                for residual in itertools.combinations(range(n), r):
                    present = sum((a, b) in edges for a, b in itertools.combinations(residual, 2))
                    missing = r * (r - 1) // 2 - present
                    gain = star_gain(x, residual)
                    assert threshold - gain == Q(4 * missing, r)
                    assert (gain >= threshold) == (missing == 0)
                    assert star_gain(z, residual) == 2 * gain
                    counts["graph_subsets"] += 1
                    counts["count_embeddings"] += 1

    # Ties, zero cut budget, and the final one-taxon residual are all included.
    for n in range(1, 8):
        for values in itertools.combinations_with_replacement(range(4), n):
            x = rational_vectors([[v] for v in values])
            for k in range(n):
                fast = optimal_scalar_star(values, k)
                brute = optimal_vector_star(x, k)
                assert fast["gain"] == brute["gain"]
                assert fast["residual_scatter"] == brute["residual_scatter"]
                counts["scalar_optima"] += 1

    # A binary tree, rather than a star; compare every order of feasible cuts.
    edges = [(0, 4), (1, 4), (4, 5), (2, 5), (3, 5)]
    x = rational_vectors([[2, -1], [0, 1], [3, 2], [-2, 1]])
    for k in range(4):
        for selected in itertools.combinations(range(len(edges)), k):
            final = connected_bins(6, edges, selected, [0, 1, 2, 3])
            if len(final) != k + 1:
                continue
            target = sum((potential(x, b) for b in final), Q()) - potential(x, range(4))
            for order in itertools.permutations(selected):
                used, total = [], Q()
                for edge in order:
                    before = connected_bins(6, edges, used, [0, 1, 2, 3])
                    used.append(edge)
                    after = connected_bins(6, edges, used, [0, 1, 2, 3])
                    old_bin = next(b for b in before if b not in after)
                    new_bins = [b for b in after if set(b) <= set(old_bin)]
                    assert len(new_bins) == 2
                    total += split_gain(x, *new_bins)
                assert total == target
                counts["sequence_orders"] += 1

    example = rational_vectors([[v] for v in [0, 0, 2, 3, 4]])
    greedy = greedy_star(example, 2)
    optimum = optimal_scalar_star([0, 0, 2, 3, 4], 2)
    assert greedy["residual"] == (0, 1, 2)
    assert greedy["gain"] == Q(152, 15)
    assert optimum["residual"] == (2, 3, 4)
    assert optimum["gain"] == Q(54, 5)
    assert optimum["gain"] - greedy["gain"] == Q(2, 3)
    report = {"status": "passed", "arithmetic": "exact rational", "counts": counts,
              "total": sum(counts.values()), "greedy_witness": {
                  "effects": [0, 0, 2, 3, 4], "cuts": 2,
                  "greedy_gain": str(greedy["gain"]), "optimal_gain": str(optimum["gain"]),
                  "gap": "2/3"},
              "lean": "source-reviewed draft; no elaboration or kernel check performed"}
    print(json.dumps(report, indent=2))
    Path(__file__).with_name("verification.json").write_text(json.dumps(report, indent=2) + "\n")


if __name__ == "__main__":
    run()
