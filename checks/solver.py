#!/usr/bin/env python3
"""Exact degree-bounded quartet optimization on a rooted weak hierarchy.

Taxa are 0,...,n-1, with outgroup 0. Integers encode cluster bitsets. The
implementation uses the new decomposition enumeration and the published
Bryant--Steel DP; weights are exact rational numbers and may be negative.
The asymptotic analysis uses n-bit set operations charged O(n); Python bigints
and dictionaries are an executable prototype, not a proved machine model.
"""
from __future__ import annotations

import argparse
import json
from collections import defaultdict
from fractions import Fraction
from itertools import combinations, product
from pathlib import Path


def bits(a):
    return [i for i in range(a.bit_length()) if a >> i & 1]


def bitset(xs):
    return sum(1 << x for x in set(xs))


def weak_hierarchy(clusters):
    return all(not ((a & b & ~c) and (a & c & ~b) and (b & c & ~a))
               for a, b, c in combinations(clusters, 3))


def closure_table(U, C):
    H = {}
    for a in bits(U):
        for b in bits(U):
            pair = (1 << a) | (1 << b)
            span = U
            for A in C:
                if pair & A == pair:
                    span &= A
            H[a, b] = span
    return H


def residual_index(C):
    """Store each unordered pair of disjoint input clusters by its union."""
    result = defaultdict(list)
    for a, b in combinations(sorted(C), 2):
        if not a & b:
            result[a | b].append((a, b))
    return result


def is_partition(parts, V, C):
    seen = 0
    for A in parts:
        if not A or A not in C or seen & A:
            return False
        seen |= A
    return seen == V


def enumerate_decompositions(U, C, degree):
    """Return all allowed partitions, plus transparent enumeration counters."""
    C = set(C)
    H = closure_table(U, C)
    index = residual_index(C)
    D = defaultdict(set)
    counters = {"residual_entries": sum(map(len, index.values())),
                "largest_residual_list": max(map(len, index.values()), default=0),
                "signatures": 0, "residual_lookups": 0, "raw_candidates": 0}

    def retain(V, P):
        counters["raw_candidates"] += 1
        if V in C and is_partition(P, V, C):
            D[V].add(tuple(sorted(P)))

    # Two children: the original three-coordinate signature.
    if degree >= 3:
        for a, aa, b in product(bits(U), repeat=3):
            V, A = H[a, b], H[a, aa]
            if A != V and A & V == A:
                retain(V, (A, V ^ A))

    if degree >= 4:
        extras = {j: list(combinations(sorted(C), j)) for j in range(max(1, degree - 4))}
        for a, aa, b, bb in product(bits(U), repeat=4):
            counters["signatures"] += 1
            V, A, B = H[a, b], H[a, aa], H[b, bb]
            if V not in C or A not in C or B not in C or A & B or (A | B) & V != A | B:
                continue
            retain(V, (A, B, V ^ (A | B)))
            # r = 4+j children, hence j <= degree-5.
            for j in range(max(0, degree - 4)):
                for E in extras[j]:
                    removed = A | B
                    ok = True
                    for F in E:
                        if removed & F or F & V != F:
                            ok = False
                            break
                        removed |= F
                    if not ok:
                        continue
                    R = V ^ removed
                    counters["residual_lookups"] += 1
                    for F, G in index.get(R, ()):
                        retain(V, (A, B, *E, F, G))
    counters["distinct_decompositions"] = sum(map(len, D.values()))
    return dict(D), counters


def qkey(a, b, c, d):
    return tuple(sorted((tuple(sorted((a, b))), tuple(sorted((c, d))))))


def pair_weight_table(n, C, weights):
    W = {}
    allbits = (1 << n) - 1
    for A in C:
        for c, d in combinations(bits(allbits ^ A), 2):
            W[A, c, d] = sum((weights.get(qkey(a, b, c, d), Fraction(0))
                             for a, b in combinations(bits(A), 2)), Fraction(0))
    return W


def local_score(n, V, P, W):
    """Published local score, avoiding double counting the 2+2 case."""
    allbits = (1 << n) - 1
    owner = {x: j for j, A in enumerate(P) for x in bits(A)}
    total = Fraction(0)
    for i, A in enumerate(P):
        for c, d in combinations(bits(allbits ^ A), 2):
            if not (((1 << c) | (1 << d)) & (V ^ A)):
                continue
            j, k = owner.get(c, -1), owner.get(d, -1)
            if j == k and j >= 0 and j < i:
                continue
            total += W[A, c, d]
    return total


def optimize(n, C, degree, weights):
    if n < 3 or degree < 3:
        raise ValueError("At least three taxa and degree at least three are required")
    U = ((1 << n) - 1) ^ 1
    C = set(C)
    if any(not A or A & U != A for A in C):
        raise ValueError("Clusters must be nonempty subsets excluding outgroup 0")
    if U not in C or any(1 << a not in C for a in range(1, n)):
        raise ValueError("All trivial clusters and the entire non-root taxon set are required")
    if not weak_hierarchy(C):
        raise ValueError("The input cluster family is not a weak hierarchy")
    D, counters = enumerate_decompositions(U, C, degree)
    W = pair_weight_table(n, C, weights)
    value, tree = {}, {}
    for V in sorted(C, key=lambda a: (a.bit_count(), a)):
        if V.bit_count() == 1:
            value[V], tree[V] = Fraction(0), bits(V)[0]
            continue
        for P in sorted(D.get(V, ())):
            if any(A not in value for A in P):
                continue
            score = local_score(n, V, P, W) + sum(value[A] for A in P)
            if V not in value or score > value[V]:
                value[V], tree[V] = score, tuple(tree[A] for A in P)
    return {"feasible": U in value,
            "score": str(value[U]) if U in value else None,
            "tree_with_outgroup": (0, tree[U]) if U in value else None,
            "counters": counters}


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("input", type=Path)
    args = ap.parse_args()
    data = json.loads(args.input.read_text())
    weights = defaultdict(Fraction)
    for entry in data.get("weights", []):
        (a,b),(c,d) = entry["split"]
        if len({a,b,c,d}) != 4:
            raise ValueError("A quartet must have four distinct taxa")
        weights[qkey(a,b,c,d)] += Fraction(str(entry["weight"]))
    result = optimize(data["taxa"], [bitset(A) for A in data["clusters"]],
                      data.get("degree", 5), weights)
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
