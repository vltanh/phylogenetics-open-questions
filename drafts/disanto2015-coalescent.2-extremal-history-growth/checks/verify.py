#!/usr/bin/env python3
"""Independent exact checks and a reproducible matching-history evaluator.

The direct oracle enumerates actual ancestral-edge maps. It does not use the
heap recursion or the extended-history recursion used by the evaluator.
Only the Python standard library is required.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
from functools import lru_cache
from itertools import product
import json
from math import log, log10
from pathlib import Path

Tree = tuple | None
LEAF = None


def leaves(t: Tree) -> int:
    return 1 if t is None else leaves(t[0]) + leaves(t[1])


def balanced(n: int) -> Tree:
    if n < 1:
        raise ValueError("a binary phylogenetic tree needs at least one taxon")
    return None if n == 1 else (balanced(n // 2), balanced(n - n // 2))


def stem(t: Tree, k: int) -> Tree:
    if k < 0:
        raise ValueError("negative stem length")
    for _ in range(k):
        t = (t, None)
    return t


def nodes(t: Tree, p: tuple = ()) -> tuple[tuple, ...]:
    return () if t is None else (p,) + nodes(t[0], p + (0,)) + nodes(t[1], p + (1,))


def prefix(a: tuple, b: tuple) -> bool:
    return b[:len(a)] == a


def is_history(t: Tree, assignment: dict[tuple, tuple]) -> bool:
    ns = nodes(t)
    return (set(assignment) == set(ns)
            and all(assignment[u] in ns and prefix(assignment[u], u) for u in ns)
            and all(not prefix(u, v) or prefix(assignment[u], assignment[v])
                    for u in ns for v in ns))


def direct_history_count(t: Tree) -> tuple[int, int]:
    ns = nodes(t)
    options = [tuple(v for v in ns if prefix(v, u)) for u in ns]
    count = considered = 0
    for values in product(*options):
        considered += 1
        count += is_history(t, dict(zip(ns, values)))
    return count, considered


def history_count(t: Tree) -> int:
    """Published extended-history recurrence, evaluated with prefix sums.

    At a node of depth d, only d+1 root-edge counts are needed. There are
    O(n^2) additions/multiplications and O(n^2) stored integer cells. This is
    an arithmetic-operation bound, not a unit-cost bit-complexity claim.
    """
    def table(s: Tree, cap: int) -> list[int]:
        if s is None:
            return [1] * (cap + 1)
        left = table(s[0], cap + 1)
        right = table(s[1], cap + 1)
        out = [0] * (cap + 1)
        for m in range(1, cap + 1):
            out[m] = out[m - 1] + left[m + 1] * right[m + 1]
        return out
    return table(t, 1)[1]


def heap_count(t: Tree, k: int) -> int:
    def table(s: Tree) -> list[int]:
        if s is None:
            return [1] * (k + 1)
        left, right = table(s[0]), table(s[1])
        out = [0] * (k + 1)
        for j in range(1, k + 1):
            out[j] = out[j - 1] + left[j] * right[j]
        return out
    return table(t)[k]


def hook(t: Tree) -> int:
    return 1 if t is None else (leaves(t) - 1) * hook(t[0]) * hook(t[1])


def heap_maps(t: Tree, k: int):
    ns = nodes(t)
    for values in product(range(k), repeat=len(ns)):
        h = dict(zip(ns, values))
        if all(not prefix(u, v) or h[u] >= h[v] for u in ns for v in ns):
            yield h


def embed_heap(t: Tree, k: int, h: dict[tuple, int]) -> dict[tuple, tuple]:
    core_prefix = (0,) * k
    out = {}
    for u in nodes(stem(t, k)):
        if len(u) < k:
            out[u] = ()
        else:
            assert prefix(core_prefix, u)
            out[u] = (0,) * (k - h[u[k:]])
    return out


@lru_cache(None)
def shapes(n: int) -> tuple[Tree, ...]:
    if n == 1:
        return (None,)
    out = set()
    for a in range(1, n):
        for l in shapes(a):
            for r in shapes(n - a):
                if repr(l) <= repr(r):
                    out.add((l, r))
    return tuple(sorted(out, key=repr))


def lower_bound(b: int, k: int) -> Fraction:
    return Fraction(b * (k + 1) ** (b - 1), 4 ** (b - 1))


def choose_core(n: int) -> tuple[int, int]:
    if n < 1:
        raise ValueError("positive taxon count required")
    k = 0 if n < 3 else min(n - 1, max(1, int(n / log(n))))
    return n - k, k


def lodgepole(n: int) -> Tree:
    if n < 1 or n % 2 == 0:
        raise ValueError("the reference lodgepole family has odd taxon count")
    t = None
    for _ in range((n - 1) // 2):
        t = (t, (None, None))
    return t


def verify() -> dict:
    stats = {"unlabeled_trees_checked": 0, "direct_map_candidates": 0,
             "heap_instances": 0, "literal_injected_maps": 0,
             "balanced_sizes": 0, "finite_lower_bound_instances": 0,
             "power_transfer_instances": 0}
    maxima = {}
    for n in range(1, 9):
        counts = []
        for t in shapes(n):
            actual, considered = direct_history_count(t)
            assert actual == history_count(t)
            assert 1 <= actual <= (n - 1) ** (n - 1)
            stats["direct_map_candidates"] += considered
            stats["unlabeled_trees_checked"] += 1
            counts.append(actual)
            for k in range(0, 7):
                assert k ** (n - 1) <= hook(t) * heap_count(t, k)
                stats["heap_instances"] += 1
        maxima[str(n)] = max(counts)
    for b in range(1, 6):
        for t in shapes(b):
            for k in range(0, 4):
                seen = set()
                for h in heap_maps(t, k + 1):
                    f = embed_heap(t, k, h)
                    assert is_history(stem(t, k), f)
                    key = tuple(sorted(f.items()))
                    assert key not in seen
                    seen.add(key)
                assert len(seen) == heap_count(t, k + 1)
                stats["literal_injected_maps"] += len(seen)
    for b in range(1, 129):
        t = balanced(b)
        assert leaves(t) == b
        assert b * hook(t) <= 4 ** (b - 1)
        stats["balanced_sizes"] += 1
        for k in (0, 1, 2, 3, 5, 11, 23):
            h = history_count(stem(t, k))
            assert 4 ** (b - 1) * h >= b * (k + 1) ** (b - 1)
            stats["finite_lower_bound_instances"] += 1
    for r in (2, 3, 4):
        threshold = (4 * r) ** r
        for n in (threshold, threshold + 1, threshold + r - 1):
            k = n // r
            b = n - k
            L = lower_bound(b, k)
            h = (L.numerator + L.denominator - 1) // L.denominator
            assert h ** r >= n ** ((r - 2) * (n - 1))
            stats["power_transfer_instances"] += 1
    benchmarks = []
    for n in (15, 31, 63, 127, 255, 511):
        b, k = choose_core(n)
        h = history_count(stem(balanced(b), k))
        L = lower_bound(b, k)
        reference = history_count(lodgepole(n))
        benchmarks.append({"taxa": n, "core": b, "handle": k,
                           "history_log10": round(log10(h), 8),
                           "lower_log10": round(log10(L.numerator)-log10(L.denominator), 8),
                           "lodgepole_log10": round(log10(reference), 8),
                           "constructed_count": str(h), "lodgepole_count": str(reference)})
    return {"status": "passed", "checks": stats, "small_matching_maxima": maxima,
            "benchmarks": benchmarks,
            "note": "Exact checks support the source proof; Lean was not compiled."}


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--taxa", type=int, help="construct and count one bush-stem tree")
    parser.add_argument("--output", type=Path, help="write JSON results")
    args = parser.parse_args()
    if args.taxa is not None:
        b, k = choose_core(args.taxa)
        h = history_count(stem(balanced(b), k))
        L = lower_bound(b, k)
        result = {"taxa": args.taxa, "core": b, "handle": k, "history_count": str(h),
                  "lower_numerator": str(L.numerator), "lower_denominator": str(L.denominator)}
    else:
        result = verify()
    raw = json.dumps(result, indent=2) + "\n"
    if args.output:
        args.output.write_text(raw)
    print(raw)


if __name__ == "__main__":
    main()
