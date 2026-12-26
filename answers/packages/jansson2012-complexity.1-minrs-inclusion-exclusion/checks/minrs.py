#!/usr/bin/env python3
"""Exact MinRS by bounded-degree inclusion-exclusion; Python standard library only.

Usage: python3 checks/minrs.py --example
       python3 checks/minrs.py input.json
Input: {"taxa": ["a", ...], "triplets": [["a", "b", "c"], ...]}
Each triplet [a,b,c] means ab|c. Taxa must be distinct strings.

This is a reference implementation, not Lean-extracted code. Integer arithmetic
is exact. `partition_coefficients` supports different allowed families per slot,
which makes witness recovery use only polynomially many coefficient queries.
"""
from __future__ import annotations

import argparse
from functools import lru_cache
import itertools
import json
from pathlib import Path


def submasks(mask):
    """Every submask, including zero, without repeats."""
    x = mask
    while True:
        yield x
        if not x:
            return
        x = (x - 1) & mask


def poly_add_into(dst, src, sign=1):
    for degree, coeff in src.items():
        value = dst.get(degree, 0) + sign * coeff
        if value:
            dst[degree] = value
        elif degree in dst:
            del dst[degree]


def poly_mul(a, b, degree_cap):
    result = {}
    for i, x in a.items():
        for j, y in b.items():
            if i + j <= degree_cap:
                result[i + j] = result.get(i + j, 0) + x * y
    return result


def partition_coefficients(c, families, cap):
    """Counts ordered exact covers of c atoms, by total cost 0..cap.

    `families[i]` maps an allowed atom-subset bitmask to its nonnegative cost
    in slot i. Empty blocks are permitted exactly when 0 occurs in that map.
    Runtime is polynomial(c, len(families), cap) * 2**c, with bounded-degree
    polynomial arithmetic. The algorithm never enumerates tuples of blocks.
    """
    if c < 0 or cap < 0:
        raise ValueError("c and cap must be nonnegative")
    full = (1 << c) - 1
    base = cap + 1
    degree_cap = base * c + cap
    transformed = []
    cache = {}
    for family in families:
        if any(b < 0 or b & ~full or w < 0 for b, w in family.items()):
            raise ValueError("invalid block mask or negative cost")
        key = tuple(sorted(family.items()))
        if key not in cache:
            table = [{} for _ in range(1 << c)]
            for block, cost in family.items():
                exponent = base * block.bit_count() + cost
                if exponent <= degree_cap:
                    table[block][exponent] = 1
            # Subset zeta transform: table[X] = sum_{B subset X} monomial(B).
            for atom in range(c):
                bit = 1 << atom
                for mask in range(1 << c):
                    if mask & bit:
                        poly_add_into(table[mask], table[mask ^ bit])
            cache[key] = table
        transformed.append(cache[key])
    total = {}
    for mask in range(1 << c):
        product = {0: 1}
        for table in transformed:
            product = poly_mul(product, table[mask], degree_cap)
            if not product:
                break
        sign = -1 if (c - mask.bit_count()) % 2 else 1
        poly_add_into(total, product, sign)
    result = [total.get(base * c + q, 0) for q in range(cap + 1)]
    assert all(x >= 0 for x in result), "IE coefficients must count exact covers"
    return result


def recover_partition(c, families, target, cap):
    """Recover a witness in at most c*len(families) coefficient queries."""
    current = [dict(f) for f in families]
    if partition_coefficients(c, current, cap)[target] <= 0:
        raise ValueError("target is infeasible")
    for slot in range(len(current)):
        for atom in range(c):
            bit = 1 << atom
            yes = {b: w for b, w in current[slot].items() if b & bit}
            candidate = list(current)
            candidate[slot] = yes
            if partition_coefficients(c, candidate, cap)[target] > 0:
                current[slot] = yes
            else:
                current[slot] = {b: w for b, w in current[slot].items() if not b & bit}
    assert all(len(f) == 1 for f in current)
    answer = [next(iter(f)) for f in current]
    assert sum(current[i][b] for i, b in enumerate(answer)) == target
    assert all(sum(bool(b & (1 << x)) for b in answer) == 1 for x in range(c))
    return answer


def aho_components(mask, triplets):
    vertices = [i for i in range(mask.bit_length()) if mask & (1 << i)]
    parent = {i: i for i in vertices}

    def root(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    for a, b, z in triplets:
        support = (1 << a) | (1 << b) | (1 << z)
        if support & mask == support:
            ra, rb = root(a), root(b)
            if ra != rb:
                parent[ra] = rb
    components = {}
    for x in vertices:
        r = root(x)
        components[r] = components.get(r, 0) | (1 << x)
    return tuple(sorted(components.values()))


def merge_components(block, components):
    result = 0
    for i, component in enumerate(components):
        if block & (1 << i):
            result |= component
    return result


def solve_indices(n, triplets, reconstruct=True):
    """Return (minimum internal nodes, witness, work statistics), or None."""
    if n < 1:
        raise ValueError("at least one taxon is required")
    full = (1 << n) - 1

    @lru_cache(None)
    def consistent(mask):
        if mask.bit_count() <= 1:
            return True
        components = aho_components(mask, triplets)
        return len(components) >= 2 and all(consistent(x) for x in components)

    if not consistent(full):
        return None
    optimum = {1 << i: 0 for i in range(n)}
    state_work = 0
    max_components = 0
    for size in range(2, n + 1):
        for chosen in itertools.combinations(range(n), size):
            mask = sum(1 << i for i in chosen)
            components = aho_components(mask, triplets)
            active = tuple(x for x in components if x.bit_count() >= 2)
            singleton = tuple(x for x in components if x.bit_count() == 1)
            c = len(active)
            assert 2 * c <= size
            family = {0: 0}
            for block in range(1, 1 << c):
                merged = merge_components(block, active)
                # Essential: a nonempty root child must be a proper taxon subset.
                # The full active block IS allowed when singleton taxa exist.
                if merged != mask:
                    family[block] = optimum[merged]
            coefficients = partition_coefficients(c, [family] * c, n)
            best = next(q for q, value in enumerate(coefficients) if value)
            optimum[mask] = best + 1
            state_work += 1 << c
            max_components = max(max_components, c)

    def trace(mask):
        if mask.bit_count() == 1:
            return mask.bit_length() - 1
        # Rebuild this local workspace; retaining every state's polynomial
        # tables or allowed family would lose the O*(2**n) space bound.
        components = aho_components(mask, triplets)
        active = tuple(x for x in components if x.bit_count() >= 2)
        singleton = tuple(x for x in components if x.bit_count() == 1)
        c = len(active)
        family = {0: 0}
        for block in range(1, 1 << c):
            merged = merge_components(block, active)
            if merged != mask:
                family[block] = optimum[merged]
        target = optimum[mask] - 1
        blocks = recover_partition(c, [family] * c, target, n)
        children = [trace(merge_components(b, active)) for b in blocks if b]
        children += [m.bit_length() - 1 for m in singleton]
        assert len(children) >= 2
        return tuple(sorted(children, key=tree_leaf_mask))

    stats = {"taxa": n, "subset_states": (1 << n) - n - 1,
             "sum_2_to_active_components": state_work,
             "max_active_components": max_components}
    return optimum[full], trace(full) if reconstruct else None, stats


def tree_leaf_mask(tree):
    if isinstance(tree, int):
        return 1 << tree
    answer = 0
    for child in tree:
        answer |= tree_leaf_mask(child)
    return answer


def internal_nodes(tree):
    return 0 if isinstance(tree, int) else 1 + sum(internal_nodes(t) for t in tree)


def newick(tree, labels):
    if isinstance(tree, int):
        label = labels[tree]
        if not label or any(ch.isspace() or ch in "()[],:;_'" for ch in label):
            return "'" + label.replace("'", "''") + "'"
        return label
    return "(" + ",".join(newick(t, labels) for t in tree) + ")"


def solve(taxa, triplets):
    if len(set(taxa)) != len(taxa) or any(not isinstance(x, str) for x in taxa):
        raise ValueError("taxa must be distinct strings")
    lookup = {name: i for i, name in enumerate(taxa)}
    normalized = set()
    for entry in triplets:
        if len(entry) != 3 or len(set(entry)) != 3 or any(x not in lookup for x in entry):
            raise ValueError("each triplet must contain three distinct listed taxa")
        a, b, c = [lookup[x] for x in entry]
        normalized.add((min(a, b), max(a, b), c))
    answer = solve_indices(len(taxa), tuple(sorted(normalized)))
    if answer is None:
        return {"consistent": False}
    cost, tree, stats = answer
    assert internal_nodes(tree) == cost
    return {"consistent": True, "minimum_internal_nodes": cost,
            "newick": newick(tree, taxa) + ";", "statistics": stats}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", nargs="?", type=Path)
    parser.add_argument("--example", action="store_true")
    args = parser.parse_args()
    if args.example:
        data = {"taxa": list("abcdefg"),
                "triplets": [["b", "c", "a"], ["b", "d", "a"],
                             ["e", "f", "a"], ["e", "g", "a"]]}
    elif args.input:
        data = json.loads(args.input.read_text())
    else:
        parser.error("give input.json or --example")
    print(json.dumps(solve(data["taxa"], data["triplets"]), indent=2))


if __name__ == "__main__":
    main()
