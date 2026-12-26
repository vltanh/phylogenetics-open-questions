#!/usr/bin/env python3
"""Independent graph enumeration and exact Boolean-mask checks."""

from collections import Counter, defaultdict
from itertools import combinations
from math import prod
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'src'))
from quartet_counts import cut_violations, ranked_counts, solve, transform


def graph_trees(n):
    trees = [frozenset((-1, leaf) for leaf in range(3))]
    for leaf in range(3, n):
        node = 1 - leaf
        trees = [
            (tree - {(u, v)}) | {tuple(sorted((node, w))) for w in (leaf, u, v)}
            for tree in trees for u, v in tree
        ]
    return trees


def adjacency(tree):
    neighbors = defaultdict(set)
    for u, v in tree:
        neighbors[u].add(v)
        neighbors[v].add(u)
    return neighbors


def path(neighbors, u, goal):
    stack = [(u, None, {u})]
    while stack:
        v, parent, vertices = stack.pop()
        if v == goal:
            return vertices
        stack.extend((w, v, vertices | {w}) for w in neighbors[v] if w != parent)
    raise ValueError('Disconnected tree')


def display_list(tree, n):
    neighbors = adjacency(tree)
    paths = {(a, b): path(neighbors, a, b) for a, b in combinations(range(n), 2)}
    possible = []
    for a, b, c, d in combinations(range(n), 4):
        for quartet in ((a, b, c, d), (a, c, b, d), (a, d, b, c)):
            if paths[quartet[:2]].isdisjoint(paths[quartet[2:]]):
                possible.append(quartet)
    return frozenset(possible)


def split_sides(tree, anchor, n):
    neighbors = adjacency(tree)
    result = []
    for a, b in tree:
        stack, side = [(a, b)], set()
        while stack:
            v, parent = stack.pop()
            if v >= 0:
                side.add(v)
            stack.extend((w, v) for w in neighbors[v] if w != parent)
        if anchor in side:
            side = set(range(n)) - side
        if 2 <= len(side) <= n - 2:
            result.append(tuple(sorted(side)))
    return tuple(result)


def direct_ordered_count(allowed):
    counts = [0] * len(allowed)
    for subset in range(1, len(allowed)):
        if subset.bit_count() == 1:
            counts[subset] = 1
        elif allowed[subset]:
            part = (subset - 1) & subset
            while part:
                counts[subset] += counts[part] * counts[subset ^ part]
                part = (part - 1) & subset
    return counts


def witness_edges(rooted, anchor):
    edges, next_junction = set(), -1

    def add(node, parent):
        nonlocal next_junction
        if isinstance(node, int):
            edges.add(tuple(sorted((parent, node))))
            return
        junction = next_junction
        next_junction -= 1
        edges.add(tuple(sorted((parent, junction))))
        for child in node:
            add(child, junction)

    add(rooted, anchor)
    return edges


if __name__ == '__main__':
    rng = Random(1708)
    for dimension in range(1, 7):
        f = [rng.randrange(-6, 7) for _ in range(1 << dimension)]
        g = [rng.randrange(-6, 7) for _ in f]
        forward = transform(f, dimension)
        transpose = transform(g, dimension, transpose=True)
        assert sum(x*y for x, y in zip(forward, g)) == sum(x*y for x, y in zip(f, transpose))
        assert transform(forward, dimension, inverse=True) == f
        reverse = transform(f, dimension, inverse=True)
        rev_transpose = transform(g, dimension, inverse=True, transpose=True)
        assert sum(x*y for x, y in zip(reverse, g)) == sum(x*y for x, y in zip(f, rev_transpose))
    print('PASS: exact zeta, inverse and transpose identities')

    comparisons = 0
    for n in range(4, 8):
        trees = [(tree, display_list(tree, n)) for tree in graph_trees(n)]
        choices = sorted(set().union(*(displays for _, displays in trees)))
        queries = [[], choices[:1], [*choices[:2], choices[0]], sorted(trees[0][1])]
        for _ in range(16):
            queries.append(rng.sample(choices, rng.randrange(min(10, len(choices)) + 1)))
            queries.append(rng.sample(sorted(rng.choice(trees)[1]), rng.randrange(n - 2)))
        for q in queries:
            expected = [tree for tree, displays in trees if set(q) <= displays]
            for anchor in (0, n - 1):
                labels = [x for x in range(n) if x != anchor]
                cuts = cut_violations(q, labels, anchor)
                for mask, count in enumerate(cuts):
                    inside = {x for i, x in enumerate(labels) if mask & (1 << i)}
                    two_crossed = sum(((a in inside) != (b in inside))
                                      and ((c in inside) != (d in inside)) for a, b, c, d in q)
                    assert count == two_crossed
                allowed = [int(v == 0) for v in cuts]
                assert ranked_counts(allowed, len(labels))[2] == direct_ordered_count(allowed)
                result = solve(n, q, anchor)
                assert result['count'] == len(expected)
                assert result['definitive'] == (len(expected) == 1)
                assert result['compatible'] == bool(expected)
                histogram = Counter(side for tree in expected for side in split_sides(tree, anchor, n))
                assert {tuple(row['side']): row['count'] for row in result['splits']} == dict(histogram)
                if expected:
                    assert set(q) <= display_list(witness_edges(result['witness'], anchor), n)
                comparisons += 1
    print(f'PASS: {comparisons} count and split-support comparisons with independent unrooted graphs')

    unique = solve(4, [(0, 1, 2, 3)])
    assert unique['compatible'] and unique['definitive'] and unique['identifies']
    one_split = solve(5, [(0, 1, 2, 3), (0, 1, 2, 4), (0, 1, 3, 4)])
    assert one_split['count'] == 3 and one_split['identifies'] and not one_split['definitive']
    ambiguous = solve(5, [(0, 1, 2, 3)])
    assert ambiguous['count'] == 5 and not ambiguous['identifies']
    incompatible = solve(4, [(0, 1, 2, 3), (0, 2, 1, 3)])
    assert not incompatible['compatible']
    print('PASS: separates definitiveness, identification, ambiguity and incompatibility')

    n = 14
    free = solve(n, [])
    assert free['count'] == prod(range(1, 2 * n - 4, 2))
    for row in free['splits']:
        a = len(row['side'])
        assert row['count'] == prod(range(1, 2 * a - 2, 2)) * prod(range(1, 2 * (n - a) - 2, 2))
    print('PASS: 14-taxon unrestricted totals and all split counts match double-factorial formulas')
