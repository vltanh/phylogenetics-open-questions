#!/usr/bin/env python3
"""Exact Noisy ordering for binary columns with exactly two occurrences of state 1.

Input JSON: taxa, sequences (strings over 0/1 or A/C), optional cutoff and weights.
Every accepted column must have exactly two 1s (or As). This explicit convention
matches the formal model. For a complemented column, swap its two symbols first.

The Held--Karp dynamic program is classical; the research result justifies using
its edge objective for the exact Noisy retained-site objective. Arithmetic is exact.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import json
from pathlib import Path


def doubletons(sequences: list[str]) -> list[frozenset[int]]:
    n = len(sequences)
    if n < 4:
        raise ValueError("At least four taxa are required.")
    if len({len(s) for s in sequences}) != 1:
        raise ValueError("All aligned sequences must have equal length.")
    if not all(set(s) <= set("01AC") for s in sequences):
        raise ValueError("Only the two-state encodings 0/1 and C/A are supported.")
    pairs = []
    for j in range(len(sequences[0])):
        pair = frozenset(i for i, s in enumerate(sequences) if s[j] in "1A")
        if len(pair) != 2:
            raise ValueError(f"Column {j} has {len(pair)} ones, not two.")
        pairs.append(pair)
    return pairs


def cycle_edges(order: tuple[int, ...] | list[int]) -> set[frozenset[int]]:
    return {frozenset((a, b)) for a, b in zip(order, order[1:] + order[:1])}


def max_weight_cycle(weights: list[list[Fraction]]) -> tuple[Fraction, tuple[int, ...]]:
    """Classical subset DP, anchored at vertex 0; O(n^2 2^n) arithmetic operations."""
    n = len(weights)
    if n < 3 or any(len(row) != n for row in weights):
        raise ValueError("Expected a square weight matrix on at least three vertices.")
    if any(weights[i][j] != weights[j][i] for i in range(n) for j in range(n)):
        raise ValueError("Weights must be symmetric.")
    dp: dict[tuple[int, int], Fraction] = {(1, 0): Fraction(0)}
    predecessor: dict[tuple[int, int], int] = {}
    full = (1 << n) - 1
    for mask in range(1, full + 1, 2):
        for last in range(n):
            state = (mask, last)
            if state not in dp:
                continue
            for nxt in range(1, n):
                if mask & (1 << nxt):
                    continue
                target = (mask | (1 << nxt), nxt)
                candidate = dp[state] + weights[last][nxt]
                if target not in dp or candidate > dp[target]:
                    dp[target] = candidate
                    predecessor[target] = last
    best_last = max(range(1, n), key=lambda j: dp[(full, j)] + weights[j][0])
    value = dp[(full, best_last)] + weights[best_last][0]
    order = [best_last]
    mask, last = full, best_last
    while last != 0:
        previous = predecessor[(mask, last)]
        mask ^= 1 << last
        last = previous
        order.append(last)
    order.reverse()
    return value, tuple(order)


def solve(data: dict, max_taxa: int = 20) -> dict:
    seqs = data["sequences"]
    n = len(seqs)
    names = data.get("taxa", [str(i) for i in range(n)])
    if len(names) != n or len(set(names)) != n:
        raise ValueError("Taxon names must be distinct and match the sequence count.")
    if n > max_taxa:
        raise ValueError(f"{n} taxa exceeds the configured exact-DP limit {max_taxa}.")
    pairs = doubletons(seqs)
    cutoff = Fraction(str(data.get("cutoff", "4/5")))
    weights = [Fraction(str(w)) for w in data.get("weights", [1] * len(pairs))]
    if len(weights) != len(pairs) or any(w < 0 for w in weights):
        raise ValueError("Provide one nonnegative rational weight per column.")
    alpha = Fraction(n - 3, n - 1)
    matrix = [[Fraction(0) for _ in range(n)] for _ in range(n)]
    for pair, weight in zip(pairs, weights):
        a, b = sorted(pair)
        matrix[a][b] += weight
        matrix[b][a] += weight
    if 0 < cutoff <= alpha:
        optimum, order = max_weight_cycle(matrix)
    else:
        order = tuple(range(n))
        optimum = sum(weights) if cutoff <= 0 else Fraction(0)
    edges = cycle_edges(order)
    scores = [alpha if pair in edges else Fraction(0) for pair in pairs]
    kept = [j for j, q in enumerate(scores) if q >= cutoff]
    retained_weight = sum((weights[j] for j in kept), Fraction(0))
    assert retained_weight == optimum
    return {
        "model": "exact-shuffle binary-doubleton Noisy",
        "taxa": n,
        "columns": len(pairs),
        "cutoff": str(cutoff),
        "positive_score": str(alpha),
        "order_indices": list(order),
        "order": [names[i] for i in order],
        "retained_columns_zero_based": kept,
        "retained_count": len(kept),
        "retained_weight": str(retained_weight),
        "column_scores": [str(q) for q in scores],
        "filtered_sequences": ["".join(s[j] for j in kept) for s in seqs],
        "algorithm": "exact Held-Karp subset dynamic program",
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    parser.add_argument("--max-taxa", type=int, default=20)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    result = solve(json.loads(args.input.read_text()), args.max_taxa)
    encoded = json.dumps(result, indent=2) + "\n"
    if args.output:
        args.output.write_text(encoded)
    else:
        print(encoded, end="")


if __name__ == "__main__":
    main()
