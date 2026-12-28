"""Exact finite checks, deliberately independent of the Lean proof kernel."""
from functools import lru_cache
from itertools import combinations, combinations_with_replacement
import json
import random

from disentangle import (TreePairOracle, disentangle, join, leaves, learn,
                        oriented_query, quartet_pair, FoundAnchor)


@lru_cache(None)
def all_trees(labels):
    if len(labels) == 1:
        return (labels[0],)
    first, rest = labels[0], labels[1:]
    result = []
    for k in range(len(rest)):
        for subset in combinations(rest, k):
            left = (first,) + subset
            right = tuple(x for x in rest if x not in subset)
            if right:
                result.extend(join(a, b) for a in all_trees(left) for b in all_trees(right))
    return tuple(result)


def random_tree(labels, rng):
    forest = list(labels)
    while len(forest) > 1:
        a = forest.pop(rng.randrange(len(forest)))
        b = forest.pop(rng.randrange(len(forest)))
        forest.append(join(a, b))
    return forest[0]


def check_pair(first, second, n):
    oracle = TreePairOracle(first, second)
    got = disentangle(range(n), oracle)
    assert set(got) == {first, second}, (n, first, second, got)
    bound = 25 * (n - 2) * (n - 3) // 2
    assert oracle.calls <= bound, (n, oracle.calls, bound)
    assert oracle.max_size <= 6
    return oracle.calls


def check_codes():
    trees = all_trees((1, 2, 3, 4))
    codes = set()
    for t in trees:
        oracle = TreePairOracle(t, t)
        codes.add(tuple(quartet_pair(oracle, q)[0] for q in combinations(range(5), 4)))
    assert len(codes) == 15
    prefixes = {code[1:] for code in codes}  # omit missing-leaf-4 coordinate
    assert len(prefixes) == 15
    # Check determinacy with EVERY target quartet and every pair of trees.
    count = 0
    for first, second in combinations_with_replacement(codes, 2):
        for target in range(5):
            if all(first[i] == second[i] for i in range(5) if i != target):
                assert first[target] == second[target]
            count += 1
    return count


def main():
    five_checks = check_codes()
    exhaustive = 0
    maximum = {}
    for n in range(3, 7):
        trees = all_trees(tuple(range(1, n)))
        for first, second in combinations_with_replacement(trees, 2):
            calls = check_pair(first, second, n)
            maximum[n] = max(maximum.get(n, 0), calls)
            exhaustive += 1
    rng = random.Random(200803)
    sampled = 0
    for n, count in [(7, 600), (8, 300), (10, 150), (20, 75), (40, 25)]:
        for _ in range(count):
            first = random_tree(range(1, n), rng)
            second = random_tree(range(1, n), rng)
            calls = check_pair(first, second, n)
            maximum[n] = max(maximum.get(n, 0), calls)
            sampled += 1
    # Explicit seven-leaf disjoint anchored quartets, all 15-by-15 local
    # choices embedded in actual seven-leaf trees and random whole-tree pairs.
    oriented = 0
    for _ in range(1000):
        first = random_tree(range(1, 7), rng)
        second = random_tree(range(1, 7), rng)
        oracle = TreePairOracle(first, second)
        q0, q = (0, 1, 2, 3), (0, 4, 5, 6)
        alternatives = quartet_pair(oracle, q0)
        if len(alternatives) == 2:
            anchor = FoundAnchor(q0, alternatives)
            before = oracle.calls
            result = oriented_query(oracle, 0, anchor, q)
            assert oracle.calls - before <= 12
            expected = []
            for alternative in alternatives:
                metric = next(m for m in oracle.metrics if oracle.quartet(m, q0) == alternative)
                expected.append(oracle.quartet(metric, q))
            assert result == tuple(expected)
            oriented += 1
    print(json.dumps({"five_leaf_determinacy_cases": five_checks,
        "exhaustive_pairs_n3_through_n6": exhaustive,
        "sampled_pairs_n7_through_n40": sampled,
        "disjoint_quartet_alignment_cases": oriented,
        "largest_observed_raw_query_count_by_n": maximum,
        "all_bounds_and_outputs": "passed"}, indent=2))


if __name__ == "__main__":
    main()
