#!/usr/bin/env python3
"""Exact checks with literal symbol changes and an independent permutation optimizer."""
from fractions import Fraction
from itertools import combinations, permutations
import json
from pathlib import Path
import random

from noisy_tsp import cycle_edges, max_weight_cycle, solve


def literal_breaks(order, pair):
    symbols = [int(v in pair) for v in order]
    return sum(a != b for a, b in zip(symbols, symbols[1:] + symbols[:1]))


def literal_score(order, pair):
    n = len(order)
    observed = literal_breaks(order, pair)
    return Fraction(sum(literal_breaks(order, q) > observed
                        for q in map(frozenset, combinations(range(n), 2))), n * (n - 1) // 2)


def sequences(n, pairs):
    return ["".join("A" if i in p else "C" for p in pairs) for i in range(n)]


def run():
    histogram_cases = 0
    for n in range(4, 21):
        order = tuple(range(n))
        edges = cycle_edges(order)
        for pair in map(frozenset, combinations(range(n), 2)):
            assert literal_score(order, pair) == (Fraction(n - 3, n - 1) if pair in edges else 0)
            histogram_cases += 1

    graph_cases = 0
    for n in (4, 5):
        all_pairs = list(map(frozenset, combinations(range(n), 2)))
        orders = [(0,) + p for p in permutations(range(1, n))]
        # Evaluate the actual score, rather than using membership to define retention.
        score_table = {order: [literal_score(order, p) for p in all_pairs] for order in orders}
        for mask in range(1 << len(all_pairs)):
            selected = [i for i in range(len(all_pairs)) if mask >> i & 1]
            graph = {all_pairs[i] for i in selected}
            cutoff = Fraction(1, 4)
            for order in orders:
                kept = sum(score_table[order][i] >= cutoff for i in selected)
                cost = sum(1 if e in graph else 2 for e in cycle_edges(order))
                assert kept + cost == 2 * n
                assert (kept == n) == (cycle_edges(order) <= graph)
                graph_cases += 1

    rng = random.Random(200804)
    weighted_cases = 0
    for n in range(4, 9):
        for _ in range(8):
            pairs = [frozenset(rng.sample(range(n), 2)) for _ in range(3 * n)]
            weights = [Fraction(rng.randrange(1, 8), rng.randrange(1, 4)) for _ in pairs]
            data = {"sequences": sequences(n, pairs), "cutoff": "1/4",
                    "weights": list(map(str, weights))}
            actual = solve(data)
            # Exhaustive literal-alignment objective, independent of the subset-DP recurrence.
            brute = max(sum((w for p, w in zip(pairs, weights)
                             if literal_breaks(order, p) == 2), Fraction(0))
                        for order in ((0,) + p for p in permutations(range(1, n))))
            assert Fraction(actual["retained_weight"]) == brute
            alpha = Fraction(n - 3, n - 1)
            for tau in (Fraction(-1), Fraction(0), alpha, alpha + Fraction(1, 100)):
                report = solve({**data, "cutoff": str(tau)})
                if tau <= 0:
                    assert report["retained_count"] == len(pairs)
                elif tau > alpha:
                    assert report["retained_count"] == 0
                else:
                    assert Fraction(report["retained_weight"]) == brute
            weighted_cases += 1

    # Equality convention at n=11 differs from the strict plotting convention.
    assert Fraction(11 - 3, 11 - 1) == Fraction(4, 5)
    assert all(Fraction(n - 3, n - 1) > Fraction(4, 5) for n in range(12, 201))
    p = Path(__file__).resolve().parents[1]
    example = json.loads((p / "examples/prism12.json").read_text())
    assert all(s.count("A") == 3 for s in example["sequences"])
    answer = solve(example)
    assert answer["columns"] == 18
    assert answer["retained_count"] == 12
    assert answer["positive_score"] == "9/11"
    (p / "examples/prism12-result.json").write_text(json.dumps(answer, indent=2) + "\n")
    print(json.dumps({"literal_histograms": histogram_cases,
                      "graph_cycle_instances": graph_cases,
                      "weighted_dp_vs_permutation_instances": weighted_cases,
                      "cutoff_boundary_checks": 189,
                      "prism12_retained": answer["retained_count"]}, indent=2))


if __name__ == "__main__":
    run()
