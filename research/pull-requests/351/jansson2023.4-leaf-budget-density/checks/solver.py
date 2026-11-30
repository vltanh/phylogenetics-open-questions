#!/usr/bin/env python3
"""Exact reference solver for compatible weighted leaf-budget triplets.

Enumeration is exponential. The mathematical reduction, not a new fast
densest-subhypergraph algorithm, is the contribution.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
from itertools import combinations
import json


def build(taxa, triplets):
    taxa = tuple(sorted(taxa))
    if not taxa:
        raise ValueError("a tree must retain at least one taxon")
    if len(taxa) == 1:
        return taxa[0]
    parent = {x: x for x in taxa}

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    relevant = [t for t in triplets if set(t[:3]) <= set(taxa)]
    for a, b, c, _ in relevant:
        parent[find(a)] = find(b)
    groups = {}
    for x in taxa:
        groups.setdefault(find(x), []).append(x)
    if len(groups) == 1:
        raise ValueError("the input triplets are incompatible; this solver requires compatibility")
    return tuple(build(group, relevant) for group in sorted(groups.values()))


def leaves(tree):
    if isinstance(tree, int):
        return frozenset([tree])
    return frozenset().union(*(leaves(c) for c in tree))


def clusters(tree):
    if isinstance(tree, int):
        return [leaves(tree)]
    return [leaves(tree)] + [C for child in tree for C in clusters(child)]


def prune(tree, selected):
    if isinstance(tree, int):
        return tree if tree in selected else None
    children = [p for child in tree if (p := prune(child, selected)) is not None]
    if not children:
        return None
    return children[0] if len(children) == 1 else tuple(children)


def score(tree, triplets):
    if tree is None:
        return Fraction(0)
    selected, hierarchy = leaves(tree), clusters(tree)
    return sum((w for a, b, c, w in triplets if {a, b, c} <= selected
                and any(a in C and b in C and c not in C for C in hierarchy)), Fraction(0))


def mass(selected, triplets):
    return sum((w for a, b, c, w in triplets if {a, b, c} <= set(selected)), Fraction(0))


def newick(tree):
    return str(tree) if isinstance(tree, int) else '(' + ','.join(map(newick, tree)) + ')'


def solve(data):
    taxa = data['taxa']
    if len(set(taxa)) != len(taxa) or any(type(x) is not int or x < 0 for x in taxa):
        raise ValueError("taxa must be distinct nonnegative integers")
    k = data['leaves']
    if type(k) is not int or not 1 <= k <= len(taxa):
        raise ValueError("leaves must be an integer between one and the taxon count")
    triplets = []
    for row in data['triplets']:
        if len(row) not in (3, 4):
            raise ValueError("a triplet row is [left, right, out, optional_weight]")
        a, b, c = row[:3]
        w = Fraction(str(row[3])) if len(row) == 4 else Fraction(1)
        if len({a, b, c}) != 3 or not {a, b, c} <= set(taxa) or w < 0:
            raise ValueError("triplets require three distinct listed taxa and nonnegative weights")
        triplets.append((a, b, c, w))
    witness = build(taxa, triplets)
    best = max(combinations(sorted(taxa), k), key=lambda S: mass(S, triplets))
    tree = prune(witness, frozenset(best))
    value = score(tree, triplets)
    assert value == mass(best, triplets)
    return {'status': 'exact compatible-input optimum', 'selected_taxa': list(best),
            'score': str(value), 'tree_newick': newick(tree) + ';',
            'compatibility_witness_newick': newick(witness) + ';'}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('input')
    args = parser.parse_args()
    with open(args.input) as f:
        print(json.dumps(solve(json.load(f)), indent=2))
