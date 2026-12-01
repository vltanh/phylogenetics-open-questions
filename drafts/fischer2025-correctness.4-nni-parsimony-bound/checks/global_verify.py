#!/usr/bin/env python3
"""Independent global Fitch checks on every labeled binary tree through n=6.

Tree pairs are arbitrary, not limited to NNI. All calculations are integral;
the finite checks supplement the uniform finite-rearrangement proof.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from pathlib import Path
import json


@lru_cache(None)
def rooted(labels):
    if len(labels) == 1:
        return (labels[0],)
    first, rest = labels[0], labels[1:]
    trees = []
    for size in range(len(rest)):
        for subset in combinations(rest, size):
            left = (first, *subset)
            right = tuple(x for x in rest if x not in subset)
            trees.extend((a, b) for a in rooted(left) for b in rooted(right))
    return tuple(trees)


def score(tree, character):
    if isinstance(tree, int):
        return 1 << ((character >> tree) & 1), 0
    a, sa = score(tree[0], character)
    b, sb = score(tree[1], character)
    overlap = a & b
    return overlap or a | b, sa + sb + int(not overlap)


def main():
    report = {
        "labeled_binary_trees": 0,
        "ordered_tree_pairs": 0,
        "cumulative_comparisons": 0,
        "monotone_weight_comparisons": 0,
        "max_leaves": 6,
    }
    for n in range(3, 7):
        trees = tuple((0, tree) for tree in rooted(tuple(range(1, n))))
        arrays = [tuple(score(tree, c)[1] for c in range(1 << n)) for tree in trees]
        histogram = Counter(arrays[0])
        assert all(Counter(a) == histogram for a in arrays)
        report["labeled_binary_trees"] += len(trees)
        # Binary jump vectors span all cutoff mixtures; use every such vector.
        m = n // 2
        jumps = tuple(product((0, 1), repeat=m))
        for f in arrays:
            for g in arrays:
                report["ordered_tree_pairs"] += 1
                deltas, crossings, equal = [], [], []
                for k in range(m + 2):
                    delta = sum(b - a for a, b in zip(f, g) if a <= k)
                    crossing = sum(a <= k < b for a, b in zip(f, g))
                    same = all((a <= k) == (b <= k) for a, b in zip(f, g))
                    assert delta >= crossing >= 0
                    assert (delta == 0) == same
                    deltas.append(delta)
                    crossings.append(crossing)
                    equal.append(same)
                    report["cumulative_comparisons"] += 1
                for jump in jumps:
                    # Include a nonzero common baseline, which cancels exactly.
                    w = tuple(3 + sum(jump[j:]) for j in range(m + 1))
                    actual = sum(w[a] * (b - a) for a, b in zip(f, g))
                    predicted = sum(lam * delta for lam, delta in zip(jump, deltas))
                    assert actual == predicted >= sum(lam * c for lam, c in zip(jump, crossings))
                    assert (actual == 0) == all(not lam or equal[k] for k, lam in enumerate(jump))
                    report["monotone_weight_comparisons"] += 1
    report.update(status="passed", lean_compiled_by_this_check=False)
    Path(__file__).with_name("global-verification.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
