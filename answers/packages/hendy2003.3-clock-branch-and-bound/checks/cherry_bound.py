#!/usr/bin/env python3
"""Exact rational cherry bounds for homogeneous clock group-based trees.

States are integers in (Z/2)^bits, with XOR as group addition.  This program
computes an upper bound, not a maximum-likelihood estimate.  Its pooling output
is accompanied by a directly checked certificate.  No third-party dependency.
"""
from __future__ import annotations

import argparse
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
import json
from pathlib import Path


def tree_tuple(tree):
    if isinstance(tree, int) and not isinstance(tree, bool):
        return tree
    if isinstance(tree, (list, tuple)) and len(tree) == 2:
        return (tree_tuple(tree[0]), tree_tuple(tree[1]))
    raise ValueError("Tree nodes must be leaf indices or binary pairs.")


def leaves(tree):
    return (tree,) if isinstance(tree, int) else leaves(tree[0]) + leaves(tree[1])


def cherries(tree):
    if isinstance(tree, int):
        return []
    a, b = tree
    if isinstance(a, int) and isinstance(b, int):
        return [tuple(sorted((a, b)))]
    return cherries(a) + cherries(b)


def remove_pair(tree, pair):
    if isinstance(tree, int):
        return None if tree in pair else tree
    a, b = (remove_pair(t, pair) for t in tree)
    if a is None:
        return b
    if b is None:
        return a
    return (a, b)


def normalize(pattern):
    return tuple(x ^ pattern[0] for x in pattern)


def likelihood(counts, probabilities):
    out = F(1)
    for n, p in zip(counts, probabilities):
        out *= p ** n
    return out


def pooled_pair(counts):
    """MLE over q[0] >= q[d], not over the narrower K3P model."""
    n = sum(counts)
    q = len(counts)
    if n == 0:
        return F(1), [F(1, q)] * q, tuple(range(q))
    pool = [0]
    total = counts[0]
    for i in sorted(range(1, q), key=lambda i: (-counts[i], i)):
        if counts[i] * len(pool) <= total:
            break
        pool.append(i)
        total += counts[i]
    level = F(total, len(pool))
    pooled = set(pool)
    assert level > 0
    assert all(F(counts[i]) >= level for i in pool if i != 0)
    assert all(F(counts[i]) <= level for i in range(q) if i not in pooled)
    fitted = [level / n if i in pooled else F(counts[i], n) for i in range(q)]
    assert sum(fitted) == 1 and all(0 <= p <= fitted[0] for p in fitted)
    return likelihood(counts, fitted), fitted, tuple(sorted(pool))


def jc_pair(counts):
    """Exact closed-parameter JC two-leaf likelihood, with all mismatch labels retained."""
    if len(counts) != 4:
        raise ValueError("The JC specialization requires exactly four states.")
    n = sum(counts)
    same = max(F(1, 4), F(counts[0], n)) if n else F(1, 4)
    fitted = [same] + [(1-same)/3] * 3
    return likelihood(counts, fitted), fitted, ()


def cell_correction(counts, difference):
    total = sum(counts)
    if total == 0:
        return F(1)
    return likelihood(counts, [F(counts[g] + counts[g ^ difference], 2 * total)
                               for g in range(len(counts))])


def split_counts(histogram, labels, pair, q):
    """Return exact cell correction and the two *restricted* count tables."""
    rest = tuple(x for x in labels if x not in pair)
    if not rest:
        raise ValueError("A cherry split requires at least one outside leaf.")
    positions = {label: i for i, label in enumerate(labels)}
    a, b = (positions[x] for x in pair)
    anchor = positions[rest[0]]
    cells = defaultdict(lambda: [0] * q)
    outside = Counter()
    pair_counts = [0] * q
    for pattern, count in histogram.items():
        d = pattern[a] ^ pattern[b]
        g = pattern[a] ^ pattern[anchor]
        r = tuple(pattern[positions[x]] ^ pattern[anchor] for x in rest)
        cells[d, r][g] += count
        outside[r] += count
        pair_counts[d] += count
    coefficient = F(1)
    for (d, _r), counts in cells.items():
        coefficient *= cell_correction(counts, d)
    assert sum(pair_counts) == sum(outside.values()) == sum(histogram.values())
    assert F(0) <= coefficient <= F(1)
    return coefficient, pair_counts, outside, rest, cells


def calculate_bound(tree, histogram, labels, bits=2, optimize_order=False, pair_model="group"):
    q = 1 << bits
    if pair_model not in ("group", "jc") or (pair_model == "jc" and q != 4):
        raise ValueError("Use model group, or model jc with alphabet_bits=2.")
    solve_pair = jc_pair if pair_model == "jc" else pooled_pair
    data = tuple(sorted((tuple(k), v) for k, v in histogram.items() if v))

    @lru_cache(None)
    def recurse(current_tree, current_labels, current_data):
        h = dict(current_data)
        if len(current_labels) == 1:
            return F(1), []
        if len(current_labels) == 2:
            counts = [0] * q
            for pattern, n in h.items():
                counts[pattern[0] ^ pattern[1]] += n
            ub, fitted, pool = solve_pair(counts)
            return ub, [{"kind": "pair", "leaves": list(current_labels),
                         "counts": counts, "pool": list(pool), "pair_model": pair_model,
                         "fitted_relaxation": list(map(str, fitted)), "bound": str(ub)}]
        options = sorted(cherries(current_tree))
        if not optimize_order:
            options = options[:1]
        best = None
        for pair in options:
            coefficient, pair_counts, outside, rest, _cells = split_counts(
                h, current_labels, pair, q)
            pair_ub, fitted, pool = solve_pair(pair_counts)
            remaining_tree = remove_pair(current_tree, pair)
            outside_ub, trace = recurse(remaining_tree, rest, tuple(sorted(outside.items())))
            bound = coefficient * pair_ub * outside_ub
            step = {"kind": "cherry", "leaves": list(pair), "pair_counts": pair_counts,
                    "pair_model": pair_model,
                    "pool": list(pool), "fitted_relaxation": list(map(str, fitted)),
                    "correction": str(coefficient), "pair_bound": str(pair_ub),
                    "outside_bound": str(outside_ub), "bound": str(bound)}
            if best is None or bound < best[0]:
                best = bound, [step] + trace
        assert best is not None
        return best

    ub, trace = recurse(tree, tuple(labels), data)
    return ub, trace, recurse.cache_info().currsize


def parse_document(document):
    bits = document.get("alphabet_bits", 2)
    if isinstance(bits, bool) or not isinstance(bits, int) or not 1 <= bits <= 8:
        raise ValueError("alphabet_bits must be an integer from 1 through 8.")
    tree = tree_tuple(document["tree"])
    labels = tuple(document.get("leaf_order", sorted(leaves(tree))))
    if len(set(leaves(tree))) != len(leaves(tree)) or set(labels) != set(leaves(tree)):
        raise ValueError("The tree and leaf_order must contain each leaf exactly once.")
    if len(labels) != len(set(labels)) or len(labels) < 2:
        raise ValueError("At least two distinct leaf labels are required.")
    hist = Counter()
    for row in document["patterns"]:
        states, n = row["states"], row["count"]
        if len(states) != len(labels) or any(not isinstance(x, int) or isinstance(x, bool)
                or not 0 <= x < 1 << bits for x in states):
            raise ValueError("Every pattern must supply one valid integer state per leaf.")
        if not isinstance(n, int) or isinstance(n, bool) or n < 0:
            raise ValueError("Counts must be nonnegative integers.")
        hist[normalize(states)] += n
    if not sum(hist.values()):
        raise ValueError("The alignment must contain at least one site.")
    return tree, hist, labels, bits


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path, help="JSON tree, leaf_order and pattern counts")
    parser.add_argument("--optimize-order", action="store_true",
                        help="minimize over every successive cherry-removal choice; exponential worst case")
    parser.add_argument("--model", choices=("group", "jc"), default="group",
                        help="group: pooled pair relaxation for K2P/K3P; jc: exact JC pair maximum")
    parser.add_argument("--incumbent", type=F,
                        help="certified lower likelihood in relative-pattern units, e.g. 1/1000")
    args = parser.parse_args()
    tree, hist, labels, bits = parse_document(json.loads(args.input.read_text()))
    bound, steps, states = calculate_bound(tree, hist, labels, bits, args.optimize_order, args.model)
    n = sum(hist.values())
    output = {"relative_pattern_upper_bound": str(bound),
              "ordered_pattern_upper_bound": str(bound / ((1 << bits) ** n)),
              "site_count": n, "alphabet_size": 1 << bits,
              "removal_order_optimized": args.optimize_order, "cached_subproblems": states,
              "assumptions": "iid sites; homogeneous clock group-based model; uniform root; equal cherry-arm kernels",
              "pair_bound": ("exact closed-parameter JC two-leaf maximum" if args.model == "jc"
                             else "q(0) >= q(d) relaxation; no claim of exact Kimura MLE"),
              "steps": steps}
    if args.incumbent is not None:
        output["prune_given_certified_incumbent"] = bound < args.incumbent
        output["incumbent_relative_pattern_likelihood"] = str(args.incumbent)
    print(json.dumps(output, indent=2))


if __name__ == "__main__":
    main()
