#!/usr/bin/env python3
"""Exact labelled-profile recurrence formalized in Recurrence.lean.

The memoized evaluator counts canonical normal marked cores without generating
core terms. It implements the same leaf/mark/fork sum as profileCount_recurrence.
The Lean proof covers countDP (the total fuel-bounded reference evaluator), not
Python's runtime, memoization machinery, or a polynomial complexity claim.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
import argparse
import json


def submultisets(marks):
    """Each distinct submultiset once, together with its complement."""
    items = tuple(sorted(Counter(marks).items()))
    for counts in product(*(range(c + 1) for _, c in items)):
        left = tuple(x for (x, _), c in zip(items, counts) for _ in range(c))
        right = tuple(x for (x, total), c in zip(items, counts) for _ in range(total - c))
        yield left, right


@lru_cache(maxsize=None)
def count_profile(ordinary, marks):
    """Both arguments are sorted tuples; ordinary contains distinct labels."""
    if not ordinary:
        return 0
    answer = int(len(ordinary) == 1 and not marks)
    multiplicities = Counter(marks)
    for label, multiplicity in multiplicities.items():
        if multiplicity == 1:
            answer += count_profile(ordinary, tuple(x for x in marks if x != label))
    if len(ordinary) > 1:
        first, rest = ordinary[0], ordinary[1:]
        splits = tuple(submultisets(marks))
        for size in range(len(rest)):
            for selected in combinations(rest, size):
                left = (first,) + selected
                right = tuple(x for x in rest if x not in selected)
                for left_marks, right_marks in splits:
                    answer += count_profile(left, left_marks) * count_profile(right, right_marks)
    return answer


def count_fixed_roles(ordinary, reticulation):
    ordinary, reticulation = tuple(sorted(ordinary)), tuple(sorted(reticulation))
    if len(set(ordinary)) != len(ordinary) or len(set(reticulation)) != len(reticulation):
        raise ValueError("Each label role must be a set.")
    return count_profile(ordinary, tuple(sorted(reticulation + reticulation)))


def count_networks(n, k):
    """Sum over actual reticulation-child label sets, as networkCountDP does."""
    if n < 0 or not 0 <= k <= n:
        return 0
    taxa = tuple(range(n))
    return sum(count_fixed_roles(tuple(x for x in taxa if x not in reticulation), reticulation)
               for reticulation in combinations(taxa, k))


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("n", type=int)
    parser.add_argument("k", type=int)
    args = parser.parse_args()
    print(json.dumps({"taxa": args.n, "reticulations": args.k,
                      "count": count_networks(args.n, args.k),
                      "memoized_profiles": count_profile.cache_info().currsize}, indent=2))
