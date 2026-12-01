#!/usr/bin/env python3
"""Independent finite checks of the concrete reroot and transportation code."""
from itertools import product
import json
from pathlib import Path
import random

import all_roots as impl


def literal_rootings(t, outside):
    if isinstance(t, int):
        return [(t, outside)]
    left, right = t
    return [(t, outside)] + literal_rootings(left, (right, outside)) + literal_rootings(right, (left, outside))


def literal_fitch(t, states):
    if isinstance(t, int):
        return 0, {states[t]}
    a, s = literal_fitch(t[0], states)
    b, u = literal_fitch(t[1], states)
    common = s.intersection(u)
    return (a + b, common) if common else (a + b + 1, s.union(u))


def brute_transport_2by3(cost, supply, demand):
    answer = None
    for first in product(*(range(d + 1) for d in demand)):
        if sum(first) != supply[0]:
            continue
        other = [d - x for d, x in zip(demand, first)]
        if sum(other) != supply[1]:
            continue
        value = sum(cost[0][j] * first[j] + cost[1][j] * other[j] for j in range(3))
        answer = value if answer is None else min(answer, value)
    assert answer is not None
    return answer


def check():
    shapes = [(0, 1), (0, (1, 2)), ((0, 1), (2, 3)),
              ((0, 1), (2, (3, 4))), ((0, (1, 2)), (3, (4, 5)))]
    character_cases = rooted_cases = 0
    for left, right in shapes:
        n = len(impl.leaves(left)) + len(impl.leaves(right))
        roots = literal_rootings(left, right) + literal_rootings(right, left)[1:]
        assert len(roots) == 2 * n - 3
        alphabet = 4 if n == 4 else 2
        for states in product(range(alphabet), repeat=n):
            obtained = impl.all_costs(left, right, states)
            raw = [literal_fitch(t, states) for t in roots]
            assert len(obtained) == len(raw)
            for (_, p, c, mask), (q, allowed) in zip(obtained, raw):
                assert p == q == raw[0][0]
                assert c == q + (0 not in allowed)
                assert mask == sum(1 << x for x in allowed)
            assert min(x[2] for x in obtained) == raw[0][0] + (0 not in states)
            character_cases += 1
            rooted_cases += len(roots)
    merge_count_cases = 0
    original = impl.merge
    for n in [2, 3, 4, 5, 20, 5000]:
        left = 0
        for k in range(1, n - 1):
            left = (left, k)
        counter = [0]

        def counted(a, b):
            counter[0] += 1
            return original(a, b)

        impl.merge = counted
        try:
            values = impl.all_costs(left, n - 1, [i % 4 for i in range(n)])
        finally:
            impl.merge = original
        assert len(values) == 2 * n - 3
        assert counter[0] == 5 * n - 8
        merge_count_cases += 1
    rng = random.Random(20261129)
    transport_cases = 0
    for _ in range(500):
        cost = [[rng.randrange(11) for _ in range(3)] for _ in range(2)]
        demand = [rng.randrange(4) for _ in range(3)]
        total = sum(demand)
        s0 = rng.randrange(total + 1)
        supply = [s0, total - s0]
        cert = impl.solve_transport(cost, supply, demand)
        assert cert["value"] == brute_transport_2by3(cost, supply, demand)
        impl.validate_transport(cost, supply, demand, cert)
        transport_cases += 1
    massive = impl.solve_transport([[2, 7], [6, 1]], [10**9, 10**9], [10**9, 10**9])
    assert massive["value"] == 3 * 10**9 and massive["augmentations"] == 2
    sample = {"edge": [[0, 1], [2, 3]],
              "sources": [{"pattern": "AAAA", "mass": 2}],
              "targets": [{"pattern": "ACCC", "mass": 1}, {"pattern": "CACC", "mass": 1}]}
    obstruction = impl.solve(sample)
    assert obstruction["minimum"] == 3
    assert obstruction["individual_root_lower_bound"] == 2
    assert [x["value"] for x in obstruction["roots"]] == [4, 3, 3, 4, 4]
    assert obstruction["optimal_roots"] == ["e1", "e2"]
    for mass in [0, 1, 2, 7, 10**9]:
        sample["sources"] = [{"pattern": "AAAA", "mass": mass}]
        sample["targets"] = [{"pattern": "ACCC", "mass": mass}]
        result = impl.solve(sample)
        assert [x["value"] for x in result["roots"]] == [2 * mass, mass, 2 * mass, 2 * mass, 2 * mass]
    sample["sources"] = [{"pattern": "AAAA", "mass": 1}]
    sample["targets"] = [{"pattern": "CCCC", "mass": 1}]
    result = impl.solve(sample)
    assert result["unrooted_lower_bound"] == 0
    assert result["individual_root_lower_bound"] == result["minimum"] == 1
    assert len(result["optimal_roots"]) == 5
    sample["target_mode"] = "capacity"
    sample["targets"] = [{"pattern": "CCCC", "mass": 10**9}, {"pattern": "ACCC", "mass": 1}]
    result = impl.solve(sample)
    assert result["minimum"] == 1 and result["slack_source_index"] == 1
    assert result["transport_supply"] == [1, 10**9]
    for root in result["roots"]:
        impl.validate_transport(root["cost_matrix"], result["transport_supply"], result["transport_demand"], root)
    # Tampering is detected by the separate integer certificate checker.
    cert = impl.solve_transport([[2, 7], [6, 1]], [1, 1], [1, 1])
    cert["row_potential"][0] += 1
    try:
        impl.validate_transport([[2, 7], [6, 1]], [1, 1], [1, 1], cert)
    except AssertionError:
        pass
    else:
        raise AssertionError("Modified dual certificate was incorrectly accepted")
    print(json.dumps({"character_cases": character_cases, "rooted_cases": rooted_cases,
                      "exact_join_count_cases": merge_count_cases,
                      "capacity_transport_cases": transport_cases,
                      "large_mass": 2 * 10**9, "large_mass_augmentations": 2,
                      "largest_caterpillar_taxa": 5000,
                      "obstruction": "minimum 3 versus pairwise lower bound 2",
                      "tampered_certificate": "rejected"}, indent=2))


if __name__ == "__main__":
    check()
