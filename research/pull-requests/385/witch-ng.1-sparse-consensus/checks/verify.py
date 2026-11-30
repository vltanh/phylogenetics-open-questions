#!/usr/bin/env python3
"""Independent dense/brute checks of values, literal ties, and integration data."""
from __future__ import annotations

from fractions import Fraction
from itertools import product
from pathlib import Path
import importlib.util
import json
import random
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "implementation"))
from sparse_consensus import solve_matching_problem, score_from_hmm_alignments, pairwise_extension


def dense(shape, weights):
    # Literal independent translation of upstream compressed dense Rust DP.
    rows = sorted({i for i, j in weights})
    cols = sorted({j for i, j in weights})
    n, m = len(rows), len(cols)
    val = [[0] * (m + 1) for _ in range(n + 1)]
    back = [[1] * (m + 1) for _ in range(n + 1)]
    for i in range(1, n + 1):
        for j in range(1, m + 1):
            w = weights.get((rows[i-1], cols[j-1]), 0)
            options = ((val[i-1][j-1] + w, 0),
                       (val[i-1][j], 1), (val[i][j-1], 2))
            best = 0
            direction = 1
            for candidate, d in options:
                if d == 0 and w <= 0:
                    continue
                if candidate > best:
                    best, direction = candidate, d
            val[i][j], back[i][j] = best, direction
    mapping = [-1] * shape[0]
    i, j = n, m
    while i > 0 and j > 0:
        direction = back[i][j]
        if direction == 0:
            i, j = i - 1, j - 1
            mapping[rows[i]] = cols[j]
        elif direction == 1:
            i -= 1
        else:
            j -= 1
    return val[n][m], mapping


def brute(shape, weights):
    points = [(i, j) for (i, j), w in sorted(weights.items()) if w > 0]
    def go(start, old_i, old_j, total):
        best = total
        for k in range(start, len(points)):
            i, j = points[k]
            if i > old_i and j > old_j:
                best = max(best, go(k + 1, i, j, total + weights[i, j]))
        return best
    return go(0, -1, -1, 0)


def check(shape, weights, do_brute=False):
    result = solve_matching_problem(shape, weights)
    value, mapping = dense(shape, weights)
    assert result.score == value, (shape, weights, result, value)
    assert result.mapping == mapping, (shape, weights, result.mapping, mapping)
    if do_brute:
        assert result.score == brute(shape, weights)
    # Independent Bellman-label audit: no Fenwick assumptions.
    previous = []
    for k, p in enumerate(result.endpoints):
        allowed = [q.value for q in previous if q.row < p.row and q.col < p.col]
        assert p.value == max([0] + allowed) + weights[p.row, p.col]
        if p.parent >= 0:
            q = result.endpoints[p.parent]
            assert p.parent < k and q.row < p.row and q.col < p.col
            assert p.value == q.value + weights[p.row, p.col]
        else:
            assert p.value == weights[p.row, p.col]
        previous.append(p)
    pairs = [(i, j) for i, j in enumerate(result.mapping) if j >= 0]
    assert all(a[1] < b[1] for a, b in zip(pairs, pairs[1:]))
    assert sum((weights[p] for p in pairs), 0) == result.score
    # Each prefix/update loop visits at most bit_length(b) nodes.
    bound = (2 * len(result.endpoints) + 1) * result.compressed_columns.bit_length()
    assert result.query_nodes + result.update_nodes <= bound
    row, columns = pairwise_extension("A" * shape[0], shape[1], result.mapping)
    assert [c for c in columns if c is not None] == list(range(shape[1]))
    assert row.replace("-", "").upper() == "A" * shape[0]
    return result


def main():
    totals = {"exhaustive_matrices": 0, "random_rational_matrices": 0,
              "binary64_replays": 0, "hmm_ensemble_instances": 0}
    for n, m in [(0, 0), (0, 4), (4, 0), (1, 4), (2, 3), (3, 3)]:
        for entries in product((0, 1, 2), repeat=n*m):
            weights = {(i, j): Fraction(entries[i*m+j])
                       for i in range(n) for j in range(m) if entries[i*m+j]}
            check((n, m), weights, do_brute=True)
            totals["exhaustive_matrices"] += 1
    rng = random.Random(20261129)
    for _ in range(1500):
        n, m = rng.randrange(1, 12), rng.randrange(1, 12)
        weights = {(i, j): Fraction(rng.randrange(-2, 9), rng.randrange(1, 8))
                   for i in range(n) for j in range(m) if rng.random() < .2}
        check((n, m), weights, do_brute=len(weights) <= 14)
        totals["random_rational_matrices"] += 1
    for _ in range(1000):
        n, m = rng.randrange(1, 10), rng.randrange(1, 10)
        choices = [0., 2.**-100, 2.**-52, .1, .2, 1., 2.**50, 2.**100]
        weights = {(i, j): rng.choice(choices) for i in range(n) for j in range(m)
                   if rng.random() < .25}
        result = solve_matching_problem((n, m), weights)
        value, mapping = dense((n, m), weights)
        assert (result.score, result.mapping) == (value, mapping)
        totals["binary64_replays"] += 1
    for _ in range(300):
        n, m = rng.randrange(1, 30), rng.randrange(1, 30)
        k = rng.randrange(1, 11)
        alignments = []
        probabilities = []
        for _h in range(k):
            length = rng.randrange(0, min(n, m) + 1)
            rows = sorted(rng.sample(range(n), length))
            cols = sorted(rng.sample(range(m), length))
            alignments.append([(i, j, rng.randrange(1, 21)) for i, j in zip(rows, cols)])
            probabilities.append(Fraction(rng.randrange(1, 10), 100))
        weights = score_from_hmm_alignments(alignments, probabilities)
        assert len(weights) <= sum(map(len, alignments)) <= k * min(n, m)
        check((n, m), weights)
        totals["hmm_ensemble_instances"] += 1
    # Parent-review witness: a naive (score, last-column, last-row) tie key fails.
    witness = {(5, 5): Fraction(10), (2, 5): Fraction(10), (1, 6): Fraction(1)}
    result = check((6, 7), witness, do_brute=True)
    assert result.mapping == [-1, -1, 5, -1, -1, -1]
    # With one input HMM, the dense compressed rectangle is still quadratic.
    n = 5000
    weights = {(i, i): Fraction(1) for i in range(n)}
    start = time.perf_counter()
    result = solve_matching_problem((n, n), weights)
    elapsed = time.perf_counter() - start
    assert result.score == n and result.mapping == list(range(n))
    totals["single_chain_scale"] = {"cells": n, "dense_rectangle_cells": n*n,
                                   "fenwick_nodes_visited": result.query_nodes + result.update_nodes,
                                   "seconds_in_this_environment": round(elapsed, 4)}
    totals["status"] = "PASS"
    print(json.dumps(totals, indent=2))


if __name__ == "__main__":
    main()
