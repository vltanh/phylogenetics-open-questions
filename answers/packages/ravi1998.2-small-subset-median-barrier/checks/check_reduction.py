#!/usr/bin/env python3
"""Independent metric, all-tied-median, and literal edit-DP checks.

The coordinating agent wrote this without using the Lean development or its
score routines. Finite tests are evidence, not a uniform proof or Lean replay.
"""
from __future__ import annotations

from itertools import combinations, product
from pathlib import Path
import json
import random


def check_case(n: int, p: int, scale: int) -> dict:
    assert 2 <= p and 2 * p + 2 <= n and 3 <= scale
    a = scale - 1
    subsets = [frozenset(s) for s in combinations(range(n), p)]
    # Letter0 is h; letters1..n are observed; the others are decoys.
    count = 1 + n + len(subsets)
    gap = count

    def distance(x, y):
        if x == y:
            return 0
        if gap in (x, y):
            return 3 * scale
        if 0 in (x, y):
            return scale
        if (x <= n) == (y <= n):
            return 2 * a
        leaf, decoy = (x, y) if x <= n else (y, x)
        return a if leaf - 1 in subsets[decoy - n - 1] else 2 * scale

    matrix = [[distance(x, y) for y in range(count + 1)] for x in range(count + 1)]
    for x in range(count + 1):
        assert matrix[x][x] == 0
        for y in range(count + 1):
            assert matrix[x][y] == matrix[y][x]
            assert x == y or matrix[x][y] > 0
            xy = matrix[x][y]
            assert all(matrix[x][z] <= xy + matrix[y][z] for z in range(count + 1))

    pool = set()
    demands = []
    median_memberships = 0
    for q in range(1, p + 1):
        for demand in combinations(range(1, n + 1), q):
            costs = [sum(matrix[x][y] for y in demand) for x in range(count)]
            best = min(costs)
            tied = {x for x, cost in enumerate(costs) if cost == best}
            assert 0 not in tied
            pool |= tied
            median_memberships += len(tied)
            demands.append((demand, best))
    assert pool == set(range(1, count))

    full_costs = [sum(matrix[x][y] for y in range(1, n + 1)) for x in range(count)]
    true_optimum = n * scale
    pool_optimum = min(2 * a * (n - 1), 2 * scale * n - (scale + 1) * p)
    assert min(full_costs) == full_costs[0] == true_optimum
    assert min(full_costs[x] for x in pool) == pool_optimum
    if p == 3 and scale == n:
        assert pool_optimum == 2 * (n - 1) ** 2

    def edit_distance(word, observed):
        """Ordinary insertion/deletion/substitution DP against a one-letter row."""
        previous = [0, 3 * scale]
        for i, letter in enumerate(word, 1):
            current = [3 * scale * i, 0]
            current[1] = min(previous[1] + 3 * scale,
                             current[0] + 3 * scale,
                             previous[0] + matrix[letter][observed])
            previous = current
        return previous[1]

    words = [()] + [(x,) for x in range(count)]
    if n <= 8:
        words += list(product(range(count), repeat=2))
        selection = "all words of lengths0,1,2; seeded length3"
    else:
        rng = random.Random((n * 100 + p) * 100 + scale)
        words += [tuple(rng.randrange(count) for _ in range(2)) for _ in range(512)]
        selection = "all words of lengths0,1; seeded lengths2,3"
    rng = random.Random(n * 10000 + p * 100 + scale)
    words += [tuple(rng.randrange(count) for _ in range(3)) for _ in range(128)]
    words = list(dict.fromkeys(words))
    word_optimum = None
    for word in words:
        scores = [edit_distance(word, y) for y in range(1, n + 1)]
        total = sum(scores)
        assert total >= true_optimum
        word_optimum = total if word_optimum is None else min(word_optimum, total)
        for demand, best in demands:
            value = sum(scores[y - 1] for y in demand)
            assert value >= best
            if len(word) != 1:
                assert value > best
    assert word_optimum == true_optimum
    return {"leaves": n, "subset_limit": p, "scale": scale,
            "letters": count, "metric_triangles": (count + 1) ** 3,
            "leaf_subsets": len(demands), "tied_median_memberships": median_memberships,
            "literal_words": len(words), "edit_distances": n * len(words),
            "word_subset_comparisons": len(words) * len(demands),
            "word_selection": selection, "optimum": true_optimum,
            "candidate_optimum": pool_optimum}


def main() -> None:
    cases = [check_case(n, p, scale) for n in range(6, 11) for p in range(2, 5)
             if 2 * p + 2 <= n for scale in (3, n, 2 * n)]
    keys = ["metric_triangles", "leaf_subsets", "tied_median_memberships",
            "literal_words", "edit_distances", "word_subset_comparisons"]
    result = {"status": "passed", "cases": len(cases),
              "totals": {key: sum(c[key] for c in cases) for key in keys},
              "details": cases, "Lean_compilation": "not run"}
    (Path(__file__).parent / "verification.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({k: v for k, v in result.items() if k != "details"}, indent=2))


if __name__ == "__main__":
    main()
