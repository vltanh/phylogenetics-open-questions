"""Sparse positive-depth binary refinement from fragment overlap distances."""

from collections import defaultdict
from dataclasses import dataclass
from fractions import Fraction
from itertools import groupby
from operator import itemgetter


class Infeasible(ValueError):
    """The observed levels are inconsistent with a positive binary tree."""


@dataclass(frozen=True, slots=True, eq=False)
class Node:
    depth: Fraction
    label: object = None
    children: tuple = ()


def fork(depth, left, right):
    if min(left.depth, right.depth) <= depth:
        raise Infeasible("Child is at or below its parent's depth")
    return Node(depth, children=(left, right))


def join(parts, lower):
    """Use unfixed depths for joins between disjoint observation components."""
    parts = list(parts)
    while len(parts) > 1:
        row = []
        for i in range(0, len(parts) - 1, 2):
            a, b = parts[i:i + 2]
            row.append(fork((lower + min(a.depth, b.depth)) / 2, a, b))
        if len(parts) % 2:
            row.append(parts[-1])
        parts = row
    return parts[0]


def group(components, lower):
    """Return a witness and an optional distinct witness for a forest."""
    if len(components) == 1:
        return components[0]
    parts = [a for a, _ in components]
    if len(parts) > 2:
        return (join([parts[0], join(parts[1:], lower)], lower),
                join([parts[1], join(parts[:1] + parts[2:], lower)], lower))
    a, b = sorted(parts, key=lambda t: (t.depth, not t.children))
    base = join(parts, lower)
    if a.children and (a.depth < b.depth or b.children):
        # Make the lowest observed level the root and mix components.
        x, y = a.children
        w = a.depth
        if b.depth == w:
            z, t = b.children
            return base, fork(w, join([x, z], w), join([y, t], w))
        return base, fork(w, x, join([y, b], w))
    for i, (_, alt) in enumerate(components):
        if alt is not None:
            return base, join([alt, parts[1 - i]], lower)
    return base, None


def connected(left, right, depth):
    a, other_a = group(left, depth)
    b, other_b = group(right, depth)
    base = fork(depth, a, b)
    if other_a is not None:
        return base, fork(depth, other_a, b)
    if other_b is not None:
        return base, fork(depth, a, other_b)
    return base, None


def refine(tips, known, lower=0):
    """Return (tree, alternative or None), or raise Infeasible.

    tips maps labels to depths. known maps distinct label pairs to LCA
    depths. Arithmetic uses fractions, treating input numbers as exact.
    """
    lower = Fraction(lower)
    values = {x: Fraction(h) for x, h in tips.items()}
    if not values or min(values.values()) <= lower:
        raise Infeasible("Expected a nonempty group with positive tip edges")
    edges = []
    for (i, j), value in known.items():
        w = Fraction(value)
        if i == j or not lower < w < min(values[i], values[j]):
            raise Infeasible("Invalid pair or pair depth")
        edges.append((w, i, j))
    edges.sort(key=itemgetter(0), reverse=True)
    parent = {x: x for x in tips}
    size = dict.fromkeys(tips, 1)
    trees = {x: (Node(h, x), None) for x, h in values.items()}

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    for w, batch in groupby(edges, key=itemgetter(0)):
        graph = defaultdict(list)
        for _, i, j in batch:
            a, b = find(i), find(j)
            if a == b:
                raise Infeasible("Pair is joined at a deeper level")
            graph[a].append(b)
            graph[b].append(a)
        color = {}
        for start in graph:
            if start in color:
                continue
            color[start] = 0
            queue = [start]
            sides = ([], [])
            for a in queue:
                sides[color[a]].append(trees[a])
                for b in graph[a]:
                    if b not in color:
                        color[b] = 1 - color[a]
                        queue.append(b)
                    elif color[b] == color[a]:
                        raise Infeasible("Odd cycle in a level quotient")
            root = max(queue, key=size.get)
            merged = connected(*sides, w)
            for a in queue:
                if a != root:
                    parent[a] = root
                    size[root] += size[a]
                    del trees[a]
            trees[root] = merged
    return group(list(trees.values()), lower)
