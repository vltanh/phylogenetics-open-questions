#!/usr/bin/env python3
"""Certify unrooted tree rearrangement distances using quartet spans."""

from argparse import ArgumentParser
from collections import defaultdict
from fractions import Fraction
from itertools import combinations
import json
from pathlib import Path


class Tree:
    def __init__(self, edges):
        graph = defaultdict(set)
        for u, v in edges:
            if u == v or v in graph[u]:
                raise ValueError("edges must be distinct and loopless")
            graph[u].add(v)
            graph[v].add(u)
        self.adj = dict(graph)
        self.leaves = frozenset(u for u, neighbors in graph.items() if len(neighbors) == 1)
        if len(self.leaves) < 3 or any(len(row) not in (1, 3) for row in graph.values()):
            raise ValueError("expected an unrooted binary tree with at least three leaves")
        if sum(map(len, graph.values())) != 2 * (len(graph) - 1):
            raise ValueError("expected a tree")
        root = min(self.leaves)
        self.parent, self.depth, self.order = self.orient(root)
        if len(self.order) != len(graph):
            raise ValueError("tree must be connected")

    def orient(self, root):
        parent = {root: None}
        depth = {root: 0}
        order = [root]
        for u in order:
            for v in sorted(self.adj[u] - parent.keys()):
                parent[v] = u
                depth[v] = depth[u] + 1
                order.append(v)
        return parent, depth, order

    def edges(self):
        return [(u, v) for u in sorted(self.adj) for v in sorted(self.adj[u]) if u < v]

    def restrict(self, taxa):
        """Canonical rooted description of the unrooted restriction, anchored at a leaf."""
        taxa = set(taxa)
        if not taxa or not taxa <= self.leaves:
            raise ValueError("restriction needs a nonempty subset of leaf labels")
        anchor = min(taxa)
        parent, _, order = self.orient(anchor)
        desc = {}
        for v in reversed(order[1:]):
            if v in self.leaves:
                desc[v] = ("leaf", v) if v in taxa else None
                continue
            children = sorted(desc[w] for w in self.adj[v] - {parent[v]} if desc[w] is not None)
            if len(children) == 1:
                desc[v] = children[0]
            else:
                desc[v] = ("node", *children) if children else None
        return anchor, desc[order[1]]

    def distance_tables(self):
        distances = {}
        spans = {}
        for a in sorted(self.leaves):
            parent, depth, order = self.orient(a)
            path = {a: frozenset((a,))}
            for u in order[1:]:
                path[u] = path[parent[u]] | {u}
            for b in self.leaves - {a}:
                distances[a, b] = depth[b]
                spans[a, b] = path[b]
        return distances, spans

    def without_leaf(self, leaf):
        if leaf not in self.leaves:
            raise ValueError("can only prune a leaf label")
        graph = {v: set(neighbors) for v, neighbors in self.adj.items()}
        parent, = graph.pop(leaf)
        graph[parent].remove(leaf)
        u, v = graph.pop(parent)
        for a, b in ((u, v), (v, u)):
            graph[a].remove(parent)
            graph[a].add(b)
        return graph, parent, (min(u, v), max(u, v))


def quartet_code(q, distance):
    a, b, c, d = q
    return min(range(3), key=(distance[a, b] + distance[c, d],
                             distance[a, c] + distance[b, d],
                             distance[a, d] + distance[b, c]).__getitem__)


def deepest_first(candidates):
    """Input entries are (depth of top vertex, quartet, connected span)."""
    occupied = set()
    results = []
    for _, quartet, span in sorted(candidates, key=lambda item: (-item[0], item[1])):
        if span.isdisjoint(occupied):
            results.append(quartet)
            occupied.update(span)
    return results


def quartet_packing(left, right):
    left_dist, left_spans = left.distance_tables()
    right_dist, right_spans = right.distance_tables()
    one, two = [], []
    for q in combinations(sorted(left.leaves), 4):
        if quartet_code(q, left_dist) == quartet_code(q, right_dist):
            continue
        for tree, spans, candidates in ((left, left_spans, one), (right, right_spans, two)):
            span = frozenset().union(*(spans[q[0], leaf] for leaf in q[1:]))
            top_depth = min(tree.depth[u] for u in span)
            candidates.append((top_depth, q, span))
    return deepest_first(one), deepest_first(two)


def rooted_mast(left, right, anchor):
    roots = []
    children = []
    orders = []
    for tree in (left, right):
        parent, _, order = tree.orient(anchor)
        roots.append(order[1])
        orders.append(order[1:])
        children.append({v: sorted(tree.adj[v] - {parent[v]}) for v in order[1:]})
    lchild, rchild = children

    # Bottom-up table so caterpillars do not depend on Python recursion depth.
    table = {}
    lorder, rorder = orders
    for u in reversed(lorder):
        for v in reversed(rorder):
            if u in left.leaves and v in right.leaves:
                table[u, v] = frozenset((u,)) if u == v else frozenset()
                continue
            choices = [table[a, v] for a in lchild[u]] + [table[u, b] for b in rchild[v]]
            if lchild[u] and rchild[v]:
                a, b = lchild[u]
                c, d = rchild[v]
                choices.extend((table[a, c] | table[b, d], table[a, d] | table[b, c]))
            table[u, v] = max(choices, key=len)
    return table[tuple(roots)] | {anchor}


def maximum_agreement_set(left, right):
    if left.leaves != right.leaves:
        raise ValueError("the two trees must have the same taxon labels")
    return max((rooted_mast(left, right, leaf) for leaf in sorted(left.leaves)), key=len)


def attach(graph, at, leaf, parent):
    a, b = at
    edges = [(u, v) for u in graph for v in graph[u] if u < v and (u, v) != at]
    return Tree(edges + [(parent, a), (parent, b), (parent, leaf)])


def leaf_moves(left, right, retained):
    fixed = set(retained)
    if len(fixed) < 3 or left.restrict(fixed) != right.restrict(fixed):
        raise ValueError("need an agreement set containing at least three taxa")
    moves = []
    for leaf in sorted(left.leaves - fixed):
        fixed.add(leaf)
        goal = right.restrict(fixed)
        if left.restrict(fixed) == goal:
            continue
        base, parent, _ = left.without_leaf(leaf)
        for at in sorted((u, v) for u in base for v in base[u] if u < v):
            candidate = attach(base, at, leaf, parent)
            if candidate.restrict(fixed) == goal:
                moves.append({"leaf": leaf, "regraft_edge": at})
                left = candidate
                break
        else:
            raise RuntimeError("target edge absent from the agreement subtree")
    return moves


def certificate(left, right):
    retained = maximum_agreement_set(left, right)
    pack_one, pack_two = quartet_packing(left, right)
    lower = max(len(pack_one), len(pack_two))
    moves = leaf_moves(left, right, retained)
    upper = len(moves)
    return {
        "quartet_packing_left": pack_one, "quartet_packing_right": pack_two,
        "agreement_set": sorted(retained), "lower_bound": lower, "upper_bound": upper,
        "certified_ratio": Fraction(upper, lower) if lower else (1 if upper == 0 else None),
        "certified_factor_two": upper <= 2 * lower,
        "moves": moves,
    }


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    opts = parser.parse_args()
    trees = json.loads(opts.input.read_text())
    report = certificate(Tree(trees["left"]), Tree(trees["right"]))
    print(json.dumps(report, default=str, indent=2))


if __name__ == "__main__":
    main()
