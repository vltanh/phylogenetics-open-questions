#!/usr/bin/env python3
"""Independent exhaustive oracle: literal definition, not the pair graph."""
from __future__ import annotations
from itertools import combinations, product
from pathlib import Path
from random import Random
import json
import math
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
from snsets import DenseTriplets, build_closed_hierarchy, partition_tree_table, triple_index


def oracle_closed(n, masks, subset):
    # The masks use colex order. Every 2-inside/1-outside triple must contain
    # only the resolved topology whose inside taxa are the cherry.
    index = 0
    for c in range(2, n):
        for b in range(1, c):
            for a in range(b):
                membership = (a in subset, b in subset, c in subset)
                if sum(membership) == 2:
                    allowed = 1 if not membership[2] else 2 if not membership[1] else 4
                    if masks[index] & (15 ^ allowed):
                        return False
                index += 1
    return True


def oracle_family(n, masks):
    return {tuple(x for x in range(n) if bits & (1 << x))
            for bits in range(1, 1 << n)
            if oracle_closed(n, masks, {x for x in range(n) if bits & (1 << x)})}


def check_one(n, masks, queries=True):
    table = DenseTriplets(n, tuple(masks))
    answer = build_closed_hierarchy(table)
    expected = oracle_family(n, masks)
    assert set(answer.clusters) == expected, (n, masks, answer.clusters, expected)
    assert len(answer.clusters) == len(expected)
    assert len(answer.clusters) <= 2*n - 1
    assert oracle_family(n, table.expanded().masks) == expected
    if queries:
        for bits in range(1, 1 << n):
            seed = tuple(x for x in range(n) if bits & (1 << x))
            candidates = [c for c in expected if all(x in c for x in seed)]
            target = min(candidates, key=len)
            assert answer.closure(seed) == target, (masks, seed, answer.closure(seed), target)
            assert answer.closure_node(seed) == answer.closure_node(seed + seed)
    return len(expected), (1 << n) - 1 if queries else 0


def main():
    result = {"dense_tables": 0, "closure_queries": 0, "oracle_closed_sets": 0,
              "nondense_expansion_tables": 0, "adversary_perturbations": 0,
              "invalid_inputs": 0}
    for n in (1, 2, 3, 4):
        for masks in product(range(1, 16), repeat=math.comb(n, 3)):
            sets, queries = check_one(n, masks)
            result["dense_tables"] += 1
            result["closure_queries"] += queries
            result["oracle_closed_sets"] += sets
    rng = Random(20261129)
    for n, repeats in ((5, 300), (6, 100), (7, 50)):
        for _ in range(repeats):
            masks = [rng.randint(1, 15) for _ in range(math.comb(n, 3))]
            sets, queries = check_one(n, masks)
            result["dense_tables"] += 1
            result["closure_queries"] += queries
            result["oracle_closed_sets"] += sets
    # Nondense inputs are NOT sent to the hierarchy algorithm. The expansion
    # theorem holds for them too, even though their closed sets need not be laminar.
    for masks in product(range(16), repeat=4):
        expanded = tuple(7 if m & 8 else m for m in masks)
        assert oracle_family(4, masks) == oracle_family(4, expanded)
        result["nondense_expansion_tables"] += 1
    # Each omitted crossing cell has a dense one-cell witness changing A's status.
    for n in range(3, 17):
        k = n // 2
        table = partition_tree_table(n, k)
        target = tuple(range(k))
        assert target in build_closed_hierarchy(table).clusters
        changes = 0
        for a, b in combinations(range(k), 2):
            for c in range(k, n):
                index = triple_index(a, b, c)
                edited = list(table.masks)
                edited[index] |= 8
                assert sum(x != y for x, y in zip(table.masks, edited)) == 1
                assert not oracle_closed(n, edited, set(target))
                assert target not in build_closed_hierarchy(DenseTriplets(n, tuple(edited))).clusters
                changes += 1
        assert changes == math.comb(k, 2) * (n-k)
        result["adversary_perturbations"] += changes
    for n, masks in ((0, ()), (-1, ()), (3, (0,)), (3, (16,)),
                     (3, (1.0,)), (3, (True,)), (3, ()), (4, (1,))):
        try:
            DenseTriplets(n, masks)
        except ValueError:
            result["invalid_inputs"] += 1
        else:
            raise AssertionError((n, masks))
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
