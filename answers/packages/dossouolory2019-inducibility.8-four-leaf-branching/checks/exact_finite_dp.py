#!/usr/bin/env python3
"""Exact finite-order companion for the E_4^3 inducibility manuscript.

This implementation is supplementary computational work, not a Lean theorem.
For each n it optimizes over child counts, total child sizes and their second
moment. It also checks the resulting optima against independent enumeration of
unlabelled rooted trees and actual four-leaf restrictions at small orders.

Only Python's standard library is required. Run with --help for options.
"""

from __future__ import annotations

import argparse
import itertools
import json
from functools import cache
from math import comb

Tree = tuple  # A leaf is (); otherwise entries are the unordered child trees.
TARGET = (((), ()), (), ())


def canonical(children):
    return tuple(sorted(children, key=repr))


@cache
def leaves(tree):
    return 1 if not tree else sum(map(leaves, tree))


def cross_count(sizes):
    """Direct root count: two leaves in one child, one in each of two others."""
    return sum(
        comb(a, 2) * sizes[j] * sizes[k]
        for i, a in enumerate(sizes)
        for j in range(len(sizes))
        for k in range(j + 1, len(sizes))
        if i not in (j, k)
    )


@cache
def count_copies(tree):
    if not tree:
        return 0
    return sum(map(count_copies, tree)) + cross_count(tuple(map(leaves, tree)))


def child_moment_score(n, a, best_child):
    return 4 * best_child + (n * n + 3 * n) * a * a - 2 * (n + 1) * a**3 + 2 * a**4


def finite_optima(order, arity):
    """Return exact optima and one realizing shape for every 1 <= n <= order.

    At root size n, 4*c(T) equals the sum of child_moment_score(n, a_i,
    c(T_i)), minus n^3 and (sum_i a_i^2)^2. Each child has a_i < n.

    The state (number of children, total leaves, sum of squared child sizes)
    has O(min(arity,n) n^3) possible entries and at most n transitions per
    entry. This intentionally simple implementation keeps an explicit witness.
    """
    if order < 1 or arity < 2:
        raise ValueError("Require order >= 1 and arity >= 2")
    values = [0] * (order + 1)
    witnesses = [()] * (order + 1)
    for n in range(2, order + 1):
        # At each layer, map (leaves used, second moment) to (score, sizes).
        layer = {(0, 0): (0, ())}
        best = None
        for k in range(1, min(arity, n) + 1):
            next_layer = {}
            for (s, q), (score, parts) in layer.items():
                for a in range(1, min(n - 1, n - s) + 1):
                    key = (s + a, q + a * a)
                    candidate = (score + child_moment_score(n, a, values[a]), parts + (a,))
                    if key not in next_layer or candidate[0] > next_layer[key][0]:
                        next_layer[key] = candidate
            if k >= 2:
                for (s, q), (score, parts) in next_layer.items():
                    if s == n:
                        value4 = score - n**3 - q * q
                        assert value4 % 4 == 0
                        candidate = (value4 // 4, parts)
                        if best is None or candidate[0] > best[0]:
                            best = candidate
            layer = {key: value for key, value in next_layer.items() if key[0] < n}
        assert best is not None
        values[n], parts = best
        witnesses[n] = canonical(witnesses[a] for a in parts)
        assert leaves(witnesses[n]) == n
        assert count_copies(witnesses[n]) == values[n]
    return values, witnesses


def partitions(total, lower=1):
    if total == 0:
        yield ()
    else:
        for a in range(lower, total + 1):
            for tail in partitions(total - a, a):
                yield (a,) + tail


@cache
def all_shapes(n, arity):
    if n == 1:
        return ((),)
    shapes = set()
    for sizes in partitions(n):
        if 2 <= len(sizes) <= arity:
            for children in itertools.product(*(all_shapes(a, arity) for a in sizes)):
                shapes.add(canonical(children))
    return tuple(sorted(shapes, key=repr))


def restriction(tree, chosen, offset=0):
    """Actual induced tree, deleting unchosen leaves and suppressing unary roots."""
    if not tree:
        return () if offset in chosen else None
    kept = []
    start = offset
    for child in tree:
        reduced = restriction(child, chosen, start)
        start += leaves(child)
        if reduced is not None:
            kept.append(reduced)
    if not kept:
        return None
    if len(kept) == 1:
        return kept[0]
    return canonical(kept)


def direct_four_leaf_count(tree):
    return sum(
        restriction(tree, frozenset(chosen)) == TARGET
        for chosen in itertools.combinations(range(leaves(tree)), 4)
    )


def independently_check(max_n=8):
    shape_count = 0
    restrictions = 0
    for arity in (3, 4, 5, max_n):
        values, witnesses = finite_optima(max_n, arity)
        for n in range(1, max_n + 1):
            maximum = 0
            for tree in all_shapes(n, arity):
                exact = direct_four_leaf_count(tree)
                assert exact == count_copies(tree), (arity, n, tree, exact)
                maximum = max(maximum, exact)
                shape_count += 1
                restrictions += comb(n, 4)
            assert maximum == values[n], (arity, n, maximum, values[n])
            assert direct_four_leaf_count(witnesses[n]) == maximum
    return {"shapes_checked_with_repeated_arity_classes": shape_count,
            "four_leaf_restrictions": restrictions, "max_order": max_n}


def check_quartic_grids(max_n=30):
    cases = 0
    for n in range(1, max_n + 1):
        for parts in partitions(n):
            p2 = sum(a*a for a in parts)
            p3 = sum(a**3 for a in parts)
            p4 = sum(a**4 for a in parts)
            g = 3*n**4 - 31*p2*n*n + 62*p3*n + 31*p2*p2 - 65*p4
            assert g >= 0, (n, parts, g)
            assert (g == 0) == (len(parts) == 1 or (len(parts) == 5 and len(set(parts)) == 1))
            if len(parts) <= 4:
                h = 2*n**4 - 21*p2*n*n + 42*p3*n + 21*p2*p2 - 44*p4
                assert h >= 0, (n, parts, h)
                assert (h == 0) == (len(parts) == 1 or (len(parts) == 4 and len(set(parts)) == 1))
            direct = cross_count(parts)
            moment4 = sum(child_moment_score(n, a, 0) for a in parts) - n**3 - p2*p2
            assert 4*direct == moment4
            cases += 1
    return {"integer_partitions_checked": cases, "max_total": max_n}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--arity", type=int, default=5)
    parser.add_argument("--order", type=int, default=20)
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--check-order", type=int, default=8)
    args = parser.parse_args()
    out = {"formal_status": "supplementary Python computation; not a Lean theorem"}
    if args.check:
        out["independent_enumeration"] = independently_check(args.check_order)
        out["quartic_grid"] = check_quartic_grids()
    values, witnesses = finite_optima(args.order, args.arity)
    out["arity"] = args.arity
    out["optima"] = [{"n": n, "copies": values[n], "four_subsets": comb(n, 4),
                      "root_sizes": sorted(map(leaves, witnesses[n]))}
                     for n in range(1, args.order + 1)]
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
