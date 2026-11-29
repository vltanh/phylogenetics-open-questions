#!/usr/bin/env python3
"""Independent exact checks. No floating point, no third-party dependencies."""
from functools import lru_cache
import itertools
import json
from pathlib import Path
import random

from minrs import (aho_components, internal_nodes, merge_components,
                   partition_coefficients, recover_partition, solve_indices,
                   submasks, tree_leaf_mask)


def all_partitions(mask):
    if not mask:
        yield ()
        return
    first = mask & -mask
    rest = mask ^ first
    for extra in submasks(rest):
        block = first | extra
        for tail in all_partitions(mask ^ block):
            yield (block,) + tail


@lru_cache(None)
def all_trees(mask):
    """All unordered rooted trees, no unary vertices, on exactly these labels."""
    if mask.bit_count() == 1:
        return (mask.bit_length() - 1,)
    result = []
    for partition in all_partitions(mask):
        if len(partition) >= 2:
            result.extend(itertools.product(*(all_trees(block) for block in partition)))
    return tuple(result)


def clusters(tree):
    if isinstance(tree, int):
        return (1 << tree,)
    return (tree_leaf_mask(tree),) + tuple(c for child in tree for c in clusters(child))


def all_triplets(n):
    return tuple((a, b, c) for a in range(n) for b in range(a + 1, n)
                 for c in range(n) if c not in (a, b))


def displayed_mask(tree, triplets):
    family = clusters(tree)
    result = 0
    for j, (a, b, c) in enumerate(triplets):
        ab = (1 << a) | (1 << b)
        if any(s & ab == ab and not s & (1 << c) for s in family):
            result |= 1 << j
    return result


def brute_table(n):
    universe = all_triplets(n)
    return universe, [(displayed_mask(t, universe), internal_nodes(t))
                      for t in all_trees((1 << n) - 1)]


def check_instance(n, request, universe, brute, reconstruct):
    compatible = [cost for displayed, cost in brute if request & displayed == request]
    expected = min(compatible) if compatible else None
    triplets = tuple(t for j, t in enumerate(universe) if request & (1 << j))
    result = solve_indices(n, triplets, reconstruct=reconstruct)
    observed = None if result is None else result[0]
    assert observed == expected, (n, triplets, observed, expected)
    if result is not None and reconstruct:
        cost, tree, _ = result
        assert internal_nodes(tree) == cost
        assert tree_leaf_mask(tree) == (1 << n) - 1
        assert displayed_mask(tree, universe) & request == request


def check_polynomials(rng):
    count = 0
    for c in range(5):
        for slots in range(5):
            # Different slot families and costs exercise the witness-recovery form.
            for _ in range(12):
                cap = rng.randrange(0, 8)
                families = [{b: rng.randrange(0, 10) for b in range(1 << c)
                             if rng.randrange(3) != 0} for _ in range(slots)]
                observed = partition_coefficients(c, families, cap)
                expected = [0] * (cap + 1)
                for plan in itertools.product(*(tuple(f) for f in families)):
                    if all(sum(bool(b & (1 << x)) for b in plan) == 1 for x in range(c)):
                        q = sum(families[i][b] for i, b in enumerate(plan))
                        if q <= cap:
                            expected[q] += 1
                assert observed == expected, (c, slots, cap, families, observed, expected)
                for q, value in enumerate(observed):
                    if value:
                        recover_partition(c, families, q, cap)
                count += 1
    return count


def printed_2018_value(n, triplets):
    """Literal Figure 2 recurrence, including omission of a one-block merge."""
    opt = {1 << i: 0 for i in range(n)}
    for size in range(2, n + 1):
        for chosen in itertools.combinations(range(n), size):
            mask = sum(1 << i for i in chosen)
            active = tuple(x for x in aho_components(mask, triplets) if x.bit_count() >= 2)
            c = len(active)
            dp = {0: 0}
            for i, component in enumerate(active):
                dp[1 << i] = opt[component]
            for width in range(2, c + 1):
                for chosen_blocks in itertools.combinations(range(c), width):
                    d = sum(1 << i for i in chosen_blocks)
                    dp[d] = min(opt[merge_components(x, active)] +
                                min(dp[d ^ x], opt[merge_components(d ^ x, active)])
                                for x in submasks(d) if x and x != d)
            opt[mask] = 1 + dp[(1 << c) - 1]
    return opt[(1 << n) - 1]


def main():
    rng = random.Random(20261129)
    polynomial_checks = check_polynomials(rng)
    exhaustive = 0
    tree_counts = {}
    for n in range(1, 5):
        universe, brute = brute_table(n)
        tree_counts[n] = len(brute)
        for request in range(1 << len(universe)):
            check_instance(n, request, universe, brute, reconstruct=True)
            exhaustive += 1
    sampled = 0
    for n, repeats in [(5, 160), (6, 60), (7, 12)]:
        universe, brute = brute_table(n)
        tree_counts[n] = len(brute)
        for i in range(repeats):
            if i % 3:
                displayed, _ = rng.choice(brute)
                request = sum(1 << j for j in range(len(universe))
                              if displayed & (1 << j) and rng.randrange(2))
            else:
                request = sum(1 << j for j in range(len(universe)) if rng.randrange(8) == 0)
            check_instance(n, request, universe, brute, reconstruct=True)
            sampled += 1
    bryant = ((1, 2, 0), (1, 3, 0), (4, 5, 0), (4, 6, 0))
    corrected = solve_indices(7, bryant)[0]
    printed = printed_2018_value(7, bryant)
    assert (printed, corrected) == (3, 2)
    result = {"status": "passed", "seed": 20261129,
              "generic_slot_family_instances": polynomial_checks,
              "exhaustive_triplet_sets_n_at_most_4": exhaustive,
              "sampled_triplet_sets_n_5_to_7": sampled,
              "independently_enumerated_rooted_tree_counts": tree_counts,
              "bryant_example": {"printed_2018_recurrence": printed,
                                 "corrected_ie_algorithm": corrected},
              "lean_compilation": "not run; source-reviewed draft"}
    out = Path(__file__).with_name("results.json")
    out.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
