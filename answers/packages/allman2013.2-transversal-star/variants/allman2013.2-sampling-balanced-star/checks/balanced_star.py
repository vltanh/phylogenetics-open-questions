#!/usr/bin/env python3
"""Exact sampling-balanced STAR from rooted, binary, multi-individual gene trees.

Input: {"loci": [{"tree": ["a1", ["b1", "c1"]],
                  "species": {"a1":"A", "b1":"B", "c1":"C"},
                  "weight": "1"}, ...]}
Tree leaves must be distinct strings; every locus must cover the same species.
Weights are nonnegative rational numbers, fixed independently of the gene trees.
Output distances are rational strings. Arithmetic-operation complexity is O(N n^2)
per locus, where N is its number of individuals and n its number of species.
The prototype is independently checked, not extracted from Lean.
"""

from __future__ import annotations

import argparse
from collections import Counter
from fractions import Fraction
import json
from pathlib import Path
from typing import Any


def as_tree(raw: Any) -> str | tuple:
    pending = [(raw, False)]
    done = []
    while pending:
        node, returning = pending.pop()
        if isinstance(node, str):
            done.append(node)
        elif isinstance(node, (tuple, list)) and len(node) == 2:
            if returning:
                right, left = done.pop(), done.pop()
                done.append((left, right))
            else:
                pending.extend(((node, True), (node[1], False), (node[0], False)))
        else:
            raise ValueError("A tree is a leaf name or a pair of child trees.")
    return done[0]


def leaves(tree):
    out, pending = [], [tree]
    while pending:
        node = pending.pop()
        if isinstance(node, str):
            out.append(node)
        else:
            pending.extend((node[1], node[0]))
    return out


def balanced_distances(tree, species):
    """Use all representatives without constructing any restricted tree."""
    tree = as_tree(tree)
    tips = leaves(tree)
    if len(tips) != len(set(tips)):
        raise ValueError("Leaf names must be distinct.")
    if set(tips) != set(species):
        raise ValueError("The species map must label exactly the tree leaves.")
    if not all(isinstance(species[x], str) for x in tips):
        raise ValueError("Species names must be strings.")
    labels = sorted(set(species.values()))
    if len(labels) < 2:
        raise ValueError("At least two represented species are required.")
    index = {s: i for i, s in enumerate(labels)}
    n = len(labels)
    totals = Counter(species.values())
    depth = [[Fraction(0) for _ in labels] for _ in labels]

    def add_branch(same, opposite):
        p = [Fraction(same[i], totals[labels[i]]) for i in range(n)]
        q = [1 - Fraction(opposite[i], totals[labels[i]]) for i in range(n)]
        zero_count = sum(x == 0 for x in q)
        nonzero_product = Fraction(1)
        for x in q:
            if x:
                nonzero_product *= x
        for a in range(n):
            for b in range(a + 1, n):
                if not p[a] or not p[b]:
                    continue
                remaining_zeros = zero_count - (q[a] == 0) - (q[b] == 0)
                avoid = Fraction(0)
                if remaining_zeros == 0:
                    avoid = nonzero_product
                    if q[a]:
                        avoid /= q[a]
                    if q[b]:
                        avoid /= q[b]
                depth[a][b] += p[a] * p[b] * (1 - avoid)

    pending, counts = [(tree, False)], []
    while pending:
        node, returning = pending.pop()
        if isinstance(node, str):
            c = [0] * n
            c[index[species[node]]] = 1
            counts.append(c)
        elif returning:
            right, left = counts.pop(), counts.pop()
            add_branch(left, right)
            add_branch(right, left)
            counts.append([a + b for a, b in zip(left, right)])
        else:
            pending.extend(((node, True), (node[1], False), (node[0], False)))
    return {
        (labels[a], labels[b]): 2 * n - 2 * depth[a][b]
        for a in range(n) for b in range(a + 1, n)
    }


def combine_loci(loci):
    if not loci:
        raise ValueError("At least one locus is required.")
    result = None
    total = Fraction(0)
    squared = Fraction(0)
    for locus in loci:
        w = Fraction(str(locus.get("weight", "1")))
        if w < 0:
            raise ValueError("Weights must be nonnegative.")
        d = balanced_distances(locus["tree"], locus["species"])
        if result is None:
            result = dict.fromkeys(d, Fraction(0))
        if d.keys() != result.keys():
            raise ValueError("Every locus must cover the same species.")
        for pair in d:
            result[pair] += w * d[pair]
        total += w
        squared += w * w
    if not total:
        raise ValueError("At least one weight must be positive.")
    return {pair: z / total for pair, z in result.items()}, total * total / squared


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    args = parser.parse_args()
    data = json.loads(args.input.read_text())
    distances, effective = combine_loci(data["loci"])
    print(json.dumps({
        "distances": [dict(a=a, b=b, distance=str(d))
                      for (a, b), d in sorted(distances.items())],
        "effective_loci": str(effective),
        "normalization": "one representative per species, rerank, then average",
    }, indent=2))


if __name__ == "__main__":
    main()
