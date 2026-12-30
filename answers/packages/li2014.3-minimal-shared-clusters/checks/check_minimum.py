"""Independent brute-force audit of the executable component solver.

Checks all two-label partial child maps through five leaves, including leaves
outside either subtree, zero costs, and unequal costs. Then checks the actual
nested-tree solver and its literal contractions against enumerated hard clades
and unrestricted partition-state optima.
"""

from __future__ import annotations

import json
import random
from itertools import combinations, product

from independent_sequences import child_sets, compatible, contraction_audit, trees
from solver import local_best, overlap_atoms, solve


def subset_union(blocks):
    out = {frozenset()}
    for block in blocks:
        out |= {a | block for a in tuple(out)}
    return out


def literal_unions(mapping):
    labels = sorted(set(mapping.values()))
    return subset_union(
        [frozenset(x for x, i in mapping.items() if i == label) for label in labels]
    )


def maps_audit():
    cases = weight_cases = 0
    rows = []
    for n in range(6):
        universe = frozenset(range(n))
        maps = [
            {x: i for x, i in enumerate(values) if i >= 0}
            for values in product((-1, 0, 1), repeat=n)
        ]
        count = 0
        for p, q in product(maps, repeat=2):
            literal = literal_unions(p) & literal_unions(q)
            atoms = overlap_atoms(universe, p, q)
            assert subset_union(atoms) == literal
            nontrivial = {s for s in literal if len(s) >= 2}
            minimum = {s for s in nontrivial if not any(t < s for t in nontrivial)}
            singleton = [next(iter(a)) for a in atoms if len(a) == 1]
            candidates = {a for a in atoms if len(a) >= 2}
            candidates |= {frozenset(pair) for pair in combinations(singleton, 2)}
            assert candidates == minimum
            for weights in (
                {x: 0 for x in universe},
                {x: 1 for x in universe},
                {x: (2 * x + p.get(x, -1) + 3 * q.get(x, -1)) % 7 for x in universe},
            ):
                got = local_best(atoms, weights)
                if not nontrivial:
                    assert got is None
                else:
                    assert got in nontrivial
                    expected = min(sum(weights[x] for x in s) for s in nontrivial)
                    assert sum(weights[x] for x in got) == expected
                weight_cases += 1
            count += 1
        cases += count
        rows.append({"leaves": n, "partial_map_pairs": count})
    return {
        "partial_map_pairs": cases,
        "weighted_minimum_cases": weight_cases,
        "sizes": rows,
    }


def literal_tree(hierarchy, n):
    children = child_sets(hierarchy, n)

    def visit(mask):
        if mask.bit_count() == 1:
            return str(mask.bit_length() - 1)
        return [visit(c) for c in children[mask]]

    return visit((1 << n) - 1)


def result_mask(result):
    return sum(1 << int(name) for block in result["cluster"] for name in block)


def trees_audit():
    rng = random.Random(201403)
    cases = weighted = sequences = 0
    cache = {}
    rows = []
    for n in range(2, 7):
        ts = trees((1 << n) - 1)
        if n <= 4:
            pairs = list(combinations(range(len(ts)), 2)) + [
                (i, i) for i in range(len(ts))
            ]
        else:
            pairs = [
                (rng.randrange(len(ts)), rng.randrange(len(ts))) for _ in range(1000)
            ]
        for i, j in pairs:
            data = {"left": literal_tree(ts[i], n), "right": literal_tree(ts[j], n)}
            hard = ts[i] | ts[j]
            allowed = frozenset(
                a for a in range(1, 1 << n) if all(compatible(a, c) for c in hard)
            )
            feasible = [a for a in allowed if a.bit_count() >= 2]
            result = solve(data)
            assert result["exists"] and result_mask(result) in feasible
            assert result["size"] == min(a.bit_count() for a in feasible)
            costs = {str(x): rng.randrange(8) for x in range(n)}
            wr = solve(dict(data, weights=costs))

            def cost(a, costs=costs, n=n):
                return sum(costs[str(x)] for x in range(n) if a >> x & 1)

            assert wr["weight"] == min(map(cost, feasible))
            weighted += 1
            key = n, allowed
            if key not in cache:
                cache[key] = contraction_audit(allowed, n)["longest_length"]
            sequence = solve(data, sequence=True)
            assert sequence["length_including_final_residual_pair"] == cache[key]
            partition = {1 << x for x in range(n)}
            for step in sequence["steps"]:
                selected = {
                    sum(1 << int(name) for name in block) for block in step["cluster"]
                }
                assert selected <= partition and len(selected) == step["size"] >= 2
                union = sum(selected)  # current blocks are disjoint
                assert union in allowed
                choices = [
                    sum(c)
                    for r in range(2, len(partition) + 1)
                    for c in combinations(partition, r)
                    if sum(c) in allowed
                ]
                # The objective counts current blocks.
                least = min(sum(b & a == b for b in partition) for a in choices)
                assert len(selected) == least
                partition -= selected
                partition.add(union)
            assert partition == {(1 << n) - 1}
            sequences += 1
            cases += 1
        rows.append({"leaves": n, "literal_tree_pairs": len(pairs)})
    return {
        "literal_tree_pairs": cases,
        "weighted_tree_cases": weighted,
        "literal_greedy_sequences": sequences,
        "distinct_optimum_families": len(cache),
        "sizes": rows,
    }


def main():
    print(
        json.dumps(
            {
                "status": "passed",
                "partial_partitions": maps_audit(),
                "literal_trees": trees_audit(),
            },
            indent=2,
        )
    )


if __name__ == "__main__":
    main()
