#!/usr/bin/env python3
"""Independent finite witnesses for the all-size anchor theorem; not its proof."""
import itertools
import json
import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from kernel import (agreement_masks, binary_trees, joined_tree, restrict,
                    rooted_clusters, solve, split_family, validate_certificate,
                    validate_tree)


def main():
    counts = {}
    for n, expected in [(3, 1), (4, 3), (5, 15), (6, 105), (7, 945)]:
        trees = binary_trees(n)
        assert len(trees) == expected
        assert len({split_family(t, n) for t in trees}) == expected
        assert all(validate_tree(t, n) for t in trees)
        counts[str(n)] = expected

    # A retention floor above the number of labels is a valid infeasible input.
    assert solve([binary_trees(3)[0]], 3, 4) is None

    originals = [((0, 1), 2), ((0, 2), 1), ((1, 2), 0)]
    anchors = ((3, 4), (5, 6))
    padded = [joined_tree(t, anchors) for t in originals]
    p_families = [split_family(t, 7) for t in padded]
    r_families = [rooted_clusters(t) for t in originals]
    assert all(validate_tree(t, 7) for t in padded)
    candidates = binary_trees(7)
    masks_table = [[agreement_masks(split_family(s, 7), p, 7)
                    for p in p_families] for s in candidates]
    root_scores = [[agreement_masks(r, p, 3)[0].bit_count()
                    for p in r_families] for r in r_families]
    full_anchors = sum(1 << x for x in range(3, 7))
    profiles, optimal_profiles, optimal_masks = 0, 0, 0
    for k in range(1, 5):
        for profile in itertools.combinations_with_replacement(range(3), k):
            rooted_loss = k * 3 - max(sum(row[i] for i in profile) for row in root_scores)
            feasible = [(j, sum(masks_table[j][i][0].bit_count() for i in profile))
                        for j in range(len(candidates))
                        if all(masks_table[j][i][0].bit_count() >= 4 for i in profile)]
            optimum = max(v for _, v in feasible)
            assert k * 7 - optimum == rooted_loss
            assert rooted_loss < 4
            for j, score in feasible:
                if score != optimum:
                    continue
                optimal_profiles += 1
                for i in profile:
                    for mask in masks_table[j][i]:
                        assert mask & full_anchors == full_anchors
                        optimal_masks += 1
                chosen = [masks_table[j][i][0] for i in profile]
                assert validate_certificate([padded[i] for i in profile], 7, 4,
                                            candidates[j], chosen)
            profiles += 1

    # Verify actual re-rooted cluster laminarity for every candidate and every anchor.
    rootings, restrictions = 0, 0
    for tree in candidates:
        splits = split_family(tree, 7)
        for a in range(3, 7):
            rooted = {s & 7 for s in splits if not (s & (1 << a))}
            assert {0, 7, 1, 2, 4} <= rooted
            assert all(not (x & y) or x & y == x or x & y == y
                       for x in rooted for y in rooted)
            rootings += 1
            for S in range(128):
                if not (S & (1 << a)):
                    continue
                for p, r in zip(p_families, r_families):
                    if restrict(splits, S) == restrict(p, S):
                        assert restrict(rooted, S & 7) == restrict(r, S & 7)
                        restrictions += 1

    # Independent complete certificate and corruption rejection.
    cert = solve(padded, 7, 4)
    assert cert is not None and cert['loss'] == 2
    assert validate_certificate(padded, 7, 4, cert['tree'], cert['masks'])
    bad = list(cert['masks']); bad[0] = 0
    assert not validate_certificate(padded, 7, 4, cert['tree'], bad)
    bad_tree = {u: neighbors.copy() for u, neighbors in cert['tree'].items()}
    bad_tree[0].add(min(bad_tree) - 1)
    assert not validate_certificate(padded, 7, 4, bad_tree, cert['masks'])

    # Test the new common-outgroup decision equivalence without a planted anchor.
    five = binary_trees(5)
    ff = [split_family(t, 5) for t in five]
    umax = [[agreement_masks(f, g, 5)[0].bit_count() for g in ff] for f in ff]
    rooted_costs = []
    for a in range(5):
        oriented = [frozenset(s for s in f if not (s & (1 << a))) for f in ff]
        # Mask enumeration still runs over all five labels; explicitly erase a.
        costs = []
        for r in oriented:
            row = []
            for p in oriented:
                best = max(mask.bit_count() for mask in range(32)
                           if not (mask & (1 << a)) and restrict(r, mask) == restrict(p, mask))
                row.append(4 - best)
            costs.append(row)
        rooted_costs.append(costs)
    outgroup_checks = 0
    for k in range(1, 4):
        for profile in itertools.combinations_with_replacement(range(15), k):
            uloss = min((sum(5 - row[i] for i in profile) for row in umax
                         if all(row[i] >= 4 for i in profile)), default=10**9)
            rloss = min(sum(row[i] for i in profile)
                        for mat in rooted_costs for row in mat)
            for budget in (0, 1):  # budget < n and q+budget <= n
                assert (uloss <= budget) == (rloss <= budget)
                outgroup_checks += 1

    result = {"binary_tree_counts": counts, "profile_optima": profiles,
              "optimal_common_trees": optimal_profiles, "optimal_retained_masks": optimal_masks,
              "literal_anchor_rootings": rootings, "matching_restriction_implications": restrictions,
              "reference_fixture_loss": cert['loss'],
              "common_outgroup_budget_checks": outgroup_checks}
    (ROOT / 'checks' / 'verification.json').write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
