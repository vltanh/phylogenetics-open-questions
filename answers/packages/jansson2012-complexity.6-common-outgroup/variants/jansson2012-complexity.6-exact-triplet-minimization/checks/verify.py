#!/usr/bin/env python3
"""Independent exact checks against literal rooted phylogenetic trees."""
from functools import lru_cache
from itertools import combinations, product
import json
import math
from pathlib import Path
import random

from minis import partition_costs, recover_blocks, solve, submasks


@lru_cache(None)
def partitions(items):
    if not items:
        return ((),)
    first, *rest = items
    out = []
    for part in partitions(tuple(rest)):
        out.append(((first,),) + part)
        for i, block in enumerate(part):
            new = list(part)
            new[i] = (first,) + block
            out.append(tuple(sorted(new, key=lambda b: b[0])))
    return tuple(out)


@lru_cache(None)
def trees(items):
    if len(items) == 1:
        return (items[0],)
    return tuple(children for part in partitions(items) if len(part) >= 2
                 for children in product(*(trees(block) for block in part)))


@lru_cache(None)
def leaves(tree):
    if isinstance(tree, int):
        return frozenset([tree])
    return frozenset().union(*(leaves(child) for child in tree))


@lru_cache(None)
def displayed(tree):
    if isinstance(tree, int):
        return frozenset()
    out = set()
    total = leaves(tree)
    for child in tree:
        own = leaves(child)
        out.update(displayed(child))
        out.update((a, b, c) for a, b in combinations(sorted(own), 2) for c in total - own)
    return frozenset(out)


def brute_partition(weights, c, cap):
    costs = []
    for mask in range(1 << c):
        answer = None
        items = tuple(i for i in range(c) if mask >> i & 1)
        for part in partitions(items):
            blocks = [sum(1 << i for i in block) for block in part]
            if any(weights[b] is None for b in blocks):
                continue
            q = sum(weights[b] for b in blocks)
            if q <= cap and (answer is None or q < answer):
                answer = q
        costs.append(answer)
    return costs


def main():
    rng = random.Random(20261129)
    partition_instances = 0
    subset_comparisons = 0
    for c in range(6):
        for _ in range(50):
            cap = 9
            weights = [0] + [rng.randrange(8) if rng.random() < .75 else None
                             for _ in range((1 << c) - 1)]
            got = partition_costs(weights, c, cap)
            expected = brute_partition(weights, c, cap)
            assert got == expected, (c, weights, got, expected)
            for mask in range(1 << c):
                if got[mask] is not None:
                    blocks = recover_blocks(weights, got, mask)
                    assert sum(blocks) == mask
                    assert sum(weights[b] for b in blocks) == got[mask]
            partition_instances += 1
            subset_comparisons += 1 << c

    instances = 0
    checked_trees = 0
    for n in range(1, 7):
        literal_trees = trees(tuple(range(n)))
        systems = [displayed(tree) for tree in literal_trees]
        expected_counts = [0, 1, 1, 4, 26, 236, 2752]
        assert len(literal_trees) == expected_counts[n]
        checked_trees += len(literal_trees)
        if n <= 4:
            inputs = set()
            for system in systems:
                entries = sorted(system)
                for mask in range(1 << len(entries)):
                    inputs.add(frozenset(t for j, t in enumerate(entries) if mask >> j & 1))
        else:
            inputs = {frozenset()}
            for _ in range(96 if n == 5 else 32):
                system = rng.choice(systems)
                inputs.add(frozenset(t for t in system if rng.random() < .6))
            inputs.update(systems[::max(1, len(systems) // 12)])
        if n >= 3:
            inputs.add(frozenset({(0, 1, 2), (0, 2, 1)}))
        if n >= 4:
            inputs.add(frozenset({(0, 1, 2), (1, 2, 3), (2, 3, 0), (0, 3, 1)}))
        for data in sorted(inputs, key=lambda x: (len(x), sorted(x))):
            feasible = [system for system in systems if data <= system]
            result = solve(n, sorted(data))
            assert result['consistent'] == bool(feasible), (n, data, result)
            assert result['local_table_entries'] <= 3**n
            if feasible:
                expected = min(map(len, feasible))
                witness = displayed(result['tree'])
                assert result['total_triplets'] == expected, (n, data, expected, result)
                assert data <= witness and len(witness) == expected
                assert result['additional_triplets'] == expected - len(data)
            instances += 1
    example = solve(7, [(1, 2, 0), (1, 3, 0), (4, 5, 0), (4, 6, 0)])
    assert example['total_triplets'] == 15 and example['additional_triplets'] == 11
    assert len(displayed(example['tree'])) == 15
    receipt = {
        'status': 'exact independent checks passed',
        'partition_instances': partition_instances,
        'partition_subset_comparisons': subset_comparisons,
        'literal_rooted_trees': checked_trees,
        'triplet_input_instances': instances,
        'max_taxa_in_exhaustive_tree_comparison': 6,
        'bryant_example': example,
        'lean': 'Not executed by this mathematical checker; current pinned build and kernels are recorded in build-repair-verification.json.'
    }
    (Path(__file__).parent / 'results.json').write_text(json.dumps(receipt, indent=2) + '\n')
    print(json.dumps(receipt, indent=2))


if __name__ == '__main__':
    main()
