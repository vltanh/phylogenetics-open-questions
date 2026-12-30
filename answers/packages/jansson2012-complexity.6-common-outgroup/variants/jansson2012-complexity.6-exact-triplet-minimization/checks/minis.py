#!/usr/bin/env python3
"""Exact MinIS by bounded-weight partition transforms.

Example input {"n": 7, "triplets": [[1,2,0],[1,3,0],[4,5,0],[4,6,0]]}.
Taxa are integers 0,...,n-1. A triple [a,b,c] means ab|c.
Costs use exact integer arithmetic.
"""
from __future__ import annotations

import argparse
import json
import math
import sys
from pathlib import Path


def submasks(mask):
    cur = mask
    while True:
        yield cur
        if not cur:
            return
        cur = (cur - 1) & mask


def partition_costs(weights, c, cap):
    """All subset partition minima, from integer-encoded zeta/Mobius transforms.

    weights[A] is a nonnegative integer or None (forbidden). Empty blocks are
    always allowed at cost zero. Padding to c slots permits any block count.
    Costs larger than cap are not reported. Return a table of 2**c optima.
    """
    if (type(c) is not int or c < 0 or type(cap) is not int or cap < 0 or
            len(weights) != 1 << c or weights[0] != 0):
        raise ValueError("Invalid partition instance")
    if any(w is not None and (type(w) is not int or w < 0) for w in weights):
        raise ValueError("Weights must be nonnegative integers")
    if c == 0:
        return [0]
    radix_bits = c * c + c + 2
    radix_mask = (1 << radix_bits) - 1
    separator = cap + 1
    limit = separator * c + cap
    modulus = 1 << (radix_bits * (limit + 1))
    zeta = [0] * (1 << c)
    zeta[0] = 1
    for a in range(1, 1 << c):
        w = weights[a]
        if w is not None and w <= cap:
            zeta[a] = 1 << (radix_bits * (separator * a.bit_count() + w))
    for bit in range(c):
        for a in range(1 << c):
            if a & (1 << bit):
                zeta[a] += zeta[a ^ (1 << bit)]
    covered = [pow(value, c, modulus) for value in zeta]
    for bit in range(c):
        for a in range(1 << c):
            if a & (1 << bit):
                covered[a] = (covered[a] - covered[a ^ (1 << bit)]) % modulus
    costs = []
    for a, polynomial in enumerate(covered):
        digits = polynomial >> (radix_bits * separator * a.bit_count())
        answer = None
        for q in range(cap + 1):
            if digits & radix_mask:
                answer = q
                break
            digits >>= radix_bits
        costs.append(answer)
    return costs


def recover_blocks(weights, costs, mask):
    """Recover a minimum partition by scanning at most O(2**c) submasks."""
    blocks = []
    while mask:
        first = mask & -mask
        chosen = None
        for a in submasks(mask):
            if not a & first:
                continue
            w, remaining = weights[a], costs[mask ^ a]
            if w is not None and remaining is not None and w + remaining == costs[mask]:
                chosen = a
                break
        if chosen is None:
            raise AssertionError("Transform optimum has no partition witness")
        blocks.append(chosen)
        mask ^= chosen
    return blocks


def aho_components(mask, triplets):
    taxa = [i for i in range(mask.bit_length()) if mask >> i & 1]
    parent = {i: i for i in taxa}

    def find(i):
        while parent[i] != i:
            parent[i] = parent[parent[i]]
            i = parent[i]
        return i

    for a, b, z in triplets:
        if mask >> a & 1 and mask >> b & 1 and mask >> z & 1:
            parent[find(a)] = find(b)
    groups = {}
    for i in taxa:
        root = find(i)
        groups[root] = groups.get(root, 0) | (1 << i)
    return sorted(groups.values(), key=lambda mask: mask & -mask)


def solve(n, raw_triplets):
    if type(n) is not int or n < 1:
        raise ValueError("n must be a positive integer")
    triplets = set()
    for entry in raw_triplets:
        if (not isinstance(entry, (list, tuple)) or len(entry) != 3 or
                any(type(x) is not int or not 0 <= x < n for x in entry) or len(set(entry)) != 3):
            raise ValueError("Each triplet needs distinct taxa in range")
        a, b, c = entry
        triplets.add((min(a, b), max(a, b), c))
    triplets = sorted(triplets)
    cap = math.comb(n, 3)
    optimum = [None] * (1 << n)
    children = {}
    local_table_entries = 0
    for s in sorted(range(1, 1 << n), key=int.bit_count):
        size = s.bit_count()
        if size == 1:
            optimum[s] = 0
            continue
        components = aho_components(s, triplets)
        c = len(components)
        full = (1 << c) - 1
        merged = [0] * (1 << c)
        for a in range(1, 1 << c):
            bit = a & -a
            merged[a] = merged[a ^ bit] | components[bit.bit_length() - 1]
        weights = [None] * (1 << c)
        weights[0] = 0
        for a in range(1, full):
            u = merged[a]
            if optimum[u] is not None:
                b = u.bit_count()
                weights[a] = optimum[u] + math.comb(b, 2) * (size - b)
        costs = partition_costs(weights, c, cap)
        local_table_entries += 1 << c
        optimum[s] = costs[full]
        if costs[full] is not None:
            children[s] = [merged[a] for a in recover_blocks(weights, costs, full)]
    all_taxa = (1 << n) - 1
    if optimum[all_taxa] is None:
        return {"consistent": False, "local_table_entries": local_table_entries}

    def tree(s):
        if s.bit_count() == 1:
            return s.bit_length() - 1
        return tuple(tree(t) for t in children[s])

    def newick(t):
        if isinstance(t, int):
            return str(t)
        return "(" + ",".join(map(newick, t)) + ")"

    result = tree(all_taxa)
    return {"consistent": True, "total_triplets": optimum[all_taxa],
            "additional_triplets": optimum[all_taxa] - len(triplets),
            "tree": result, "newick": newick(result) + ";",
            "local_table_entries": local_table_entries}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", nargs="?", help="JSON file; stdin if omitted")
    args = parser.parse_args()
    data = json.loads(Path(args.input).read_text()) if args.input else json.load(sys.stdin)
    print(json.dumps(solve(data["n"], data["triplets"]), indent=2))
