#!/usr/bin/env python3
"""Independent labelled-tree enumeration validates the RF-ball algorithm."""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import factorial
import json
from cherry_ball import (cherry_ball, cherries, clusters, half_rf, is_leaf,
                         leaves, null_distribution, parse_newick, pvalues)


@lru_cache(None)
def all_trees(labels):
    if len(labels) == 1:
        return (labels[0],)
    result = []
    # Unique unordered split: its left block contains the smallest leaf.
    first, *rest = labels
    for size in range(len(rest)):
        for selected in combinations(rest, size):
            left = (first,) + selected
            chosen = set(left)
            right = tuple(x for x in labels if x not in chosen)
            result.extend((a, b) for a in all_trees(left) for b in all_trees(right))
    return tuple(result)


def shape(tree):
    if is_leaf(tree):
        return "x"
    a, b = sorted((shape(tree[0]), shape(tree[1])))
    return "(" + a + b + ")"


def yule_weight(tree):
    def denominator(t):
        if is_leaf(t):
            return 1
        return (len(leaves(t)) - 1) * denominator(t[0]) * denominator(t[1])
    n = len(leaves(tree))
    return Fraction(2 ** (n - 1), factorial(n) * denominator(tree))


def verify_local():
    profiles = {1: {(1, 0, 0), (0, 1, 0)}}
    checked = 0
    for total in range(2, 12):
        values = set()
        for left in range(1, total):
            for sl, tl, cl in profiles[left]:
                for sr, tr, cr in profiles[total - left]:
                    extra = int((sl, tl) == (1, 0) and (sr, tr) == (1, 0))
                    values.add((sl + sr, tl + tr, cl + cr + extra))
        profiles[total] = values
        for s in range(total + 1):
            t = total - s
            actual = {c for ss, tt, c in values if (ss, tt) == (s, t)}
            expected = set(range(int(t == 0), s // 2 + 1))
            assert actual == expected, (s, t, actual, expected)
            checked += 1
    return checked


def main():
    tree_pairs = radius_checks = witness_checks = law_checks = 0
    local_checks = verify_local()
    per_n = []
    for n in range(2, 8):
        trees = all_trees(tuple(range(n)))
        representatives = {}
        for t in trees:
            representatives.setdefault(shape(t), t)
        targets = [(t, clusters(t), cherries(t)) for t in trees]
        for original in representatives.values():
            original_clusters = clusters(original)
            exact = [set() for _ in range(n - 1)]
            for target, target_clusters, count in targets:
                distance = len(original_clusters - target_clusters)
                exact[distance].add(count)
                tree_pairs += 1
            reachable = set()
            for radius in range(n - 1):
                reachable |= exact[radius]
                actual = cherry_ball(original, radius)
                assert set(actual) == reachable, (n, shape(original), radius, actual, reachable)
                radius_checks += 1
                for count, witness in actual.items():
                    assert leaves(witness) == leaves(original)
                    assert cherries(witness) == count
                    assert half_rf(original, witness) <= radius
                    witness_checks += 1
        pda = {c: Fraction(v, len(trees)) for c, v in Counter(cherries(t) for t in trees).items()}
        yule = {}
        for t in trees:
            c = cherries(t)
            yule[c] = yule.get(c, Fraction(0)) + yule_weight(t)
        for name, enumerated in (("yule", yule), ("pda", pda)):
            law = null_distribution(n, name)
            assert law == enumerated and sum(law.values()) == 1
            for side in ("lower", "upper", "two_sided"):
                p = {c: pvalues(law, c)[side] for c in law}
                for threshold in set(p.values()):
                    assert sum(m for c, m in law.items() if p[c] <= threshold) <= threshold
                    law_checks += 1
        per_n.append({"n": n, "labelled_trees": len(trees), "source_shapes": len(representatives)})
    # A genuinely topology-dependent radius: two pitchforks need radius two
    # to reach three cherries. The universal |C(T)-C(U)| <= half-RF bound misses it.
    hard = parse_newick("((a,(b,c)),(d,(e,f)));")
    assert set(cherry_ball(hard, 1)) == {2}
    assert set(cherry_ball(hard, 2)) == {1, 2, 3}
    assert cherry_ball("a", 0) == {0: "a"}
    assert set(cherry_ball(("a", "b"), 5)) == {1}
    report = {"status": "pass", "local_profiles": local_checks,
              "source_target_pairs": tree_pairs, "radius_checks": radius_checks,
              "witness_checks": witness_checks, "exact_null_checks": law_checks,
              "enumeration": per_n,
              "lean_compilation": "not run (requested draft workflow)"}
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
