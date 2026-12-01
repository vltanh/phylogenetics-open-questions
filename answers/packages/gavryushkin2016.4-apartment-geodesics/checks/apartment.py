"""Exact common-apartment t-space geodesics; Python standard library only.

Trees have nonnegative rational node times. Leaves are distinct integers.
An apartment is specified by a spanning tree on these leaves. The recognition
certificate checks that every input clade induces a connected subtree.
No numerical optimization or floating-point distance assertion is used.
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import combinations
import json
import sys


@dataclass(frozen=True)
class Node:
    time: Q
    children: tuple


def leaves(t):
    if isinstance(t, int):
        return frozenset([t])
    return frozenset().union(*(leaves(c) for c in t.children))


def normalize(t):
    """Suppress equal-time parent-child refinements of a quotient time tree."""
    if isinstance(t, int):
        return t
    children = []
    for c in t.children:
        c = normalize(c)
        children.extend(c.children if isinstance(c, Node) and c.time == t.time else [c])
    return Node(t.time, tuple(children))


def parse(t):
    if isinstance(t, int):
        return t
    node = Node(Q(t["time"]), tuple(parse(c) for c in t["children"]))
    if len(node.children) < 2 or node.time < 0:
        raise ValueError("Internal nodes need at least two children and nonnegative times")
    sets = [leaves(c) for c in node.children]
    if sum(map(len, sets)) != len(frozenset().union(*sets)):
        raise ValueError("Leaf labels must be distinct")
    if any(isinstance(c, Node) and c.time > node.time for c in node.children):
        raise ValueError("Node times must increase toward the root")
    return normalize(node)


def encode(t):
    if isinstance(t, int):
        return t
    return {"time": str(t.time), "children": [encode(c) for c in t.children]}


def clades(t):
    if isinstance(t, int):
        return []
    return [leaves(t)] + [s for c in t.children for s in clades(c)]


def pair_tables(t):
    """All MRCA times and numbers of containing internal clades in O(n^2)."""
    heights, depths = {}, {}

    def visit(x, depth):
        if isinstance(x, int):
            return [x]
        child_sets = [visit(c, depth + 1) for c in x.children]
        for a, b in combinations(child_sets, 2):
            for u in a:
                for v in b:
                    e = tuple(sorted((u, v)))
                    heights[e], depths[e] = x.time, depth
        return [v for c in child_sets for v in c]

    visit(t, 1)
    return heights, depths


class UnionFind:
    def __init__(self, vertices):
        self.parent = {v: v for v in vertices}

    def find(self, v):
        while self.parent[v] != v:
            self.parent[v] = self.parent[self.parent[v]]
            v = self.parent[v]
        return v

    def union(self, u, v):
        u, v = self.find(u), self.find(v)
        if u == v:
            return False
        self.parent[v] = u
        return True


def validate_support(vertices, edges, family):
    vertices = set(vertices)
    uf = UnionFind(vertices)
    if len(edges) != max(0, len(vertices) - 1):
        return False
    for u, v in edges:
        if u not in vertices or v not in vertices or not uf.union(u, v):
            return False
    return all(sum(u in c and v in c for u, v in edges) == len(c) - 1
               for c in family)


def recognize(trees):
    """Recognize a common spanning-tree apartment using dense maximum Prim.

    Returns the maximizer even on failure; (score,bound) is the finite
    obstruction certificate. Failure excludes this apartment class only.
    """
    if not trees:
        raise ValueError("At least one tree is required")
    trees = [normalize(t) for t in trees]
    vertices = sorted(leaves(trees[0]))
    if any(sorted(leaves(t)) != vertices for t in trees):
        raise ValueError("Every tree must have the same leaf labels")
    weights = {e: 0 for e in combinations(vertices, 2)}
    bound = 0
    for t in trees:
        _, d = pair_tables(t)
        bound += sum(len(c) - 1 for c in clades(t))
        for e in weights:
            weights[e] += d[e]
    edges = []
    if vertices:
        used = {vertices[0]}
        best = {v: (weights[tuple(sorted((vertices[0], v)))], vertices[0])
                for v in vertices[1:]}
        while best:
            v = max(best, key=lambda x: (best[x][0], -x))
            _, u = best.pop(v)
            edges.append(tuple(sorted((u, v))))
            used.add(v)
            for z in best:
                w = weights[tuple(sorted((v, z)))]
                if w > best[z][0]:
                    best[z] = (w, v)
    edges.sort()
    score = sum(weights[e] for e in edges)
    success = score == bound
    times = []
    for t in trees:
        h, _ = pair_tables(t)
        times.append([h[e] for e in edges])
        if success and not validate_support(vertices, edges, clades(t)):
            raise AssertionError("Recognition and direct support check disagree")
    return {"vertices": vertices, "edges": edges, "score": score,
            "bound": bound, "success": success,
            "times": times}


def caterpillar_support(target, order):
    """Build a target-compatible tree whose induced prefixes are connected.

    `order` is the leaf order of the caterpillar endpoint, with its first
    cherry in either order. Each merge connects minimum representatives.
    """
    target = normalize(target)
    rank = {v: i for i, v in enumerate(order)}
    if set(rank) != set(leaves(target)) or len(rank) != len(order):
        raise ValueError("Order must list every leaf once")
    edges = []

    def visit(t):
        if isinstance(t, int):
            return t
        reps = [visit(c) for c in t.children]
        low = min(reps, key=rank.__getitem__)
        edges.extend(tuple(sorted((low, v))) for v in reps if v != low)
        return low

    visit(target)
    edges.sort()
    family = clades(target) + [frozenset(order[:i]) for i in range(2, len(order)+1)]
    if not validate_support(order, edges, family):
        raise AssertionError("Caterpillar support construction failed")
    return edges


def reconstruct(vertices, edges, times):
    """Single linkage on a weighted spanning tree, grouping equal times."""
    if len(edges) != len(times):
        raise ValueError("One time is required per edge")
    if any(h < 0 for h in times):
        raise ValueError("Times must be nonnegative")
    if not validate_support(vertices, edges, [frozenset(vertices)]):
        raise ValueError("Edges must be a spanning tree")
    uf = UnionFind(vertices)
    components = {v: v for v in vertices}
    for time in sorted(set(times)):
        old = {uf.find(v): components[uf.find(v)] for v in vertices}
        for e, h in zip(edges, times):
            if h == time:
                uf.union(*e)
        groups = {}
        for root, tree in old.items():
            groups.setdefault(uf.find(root), []).append(tree)
        components = {root: (cs[0] if len(cs) == 1 else Node(time, tuple(
            sorted(cs, key=lambda x: min(leaves(x))))))
                      for root, cs in groups.items()}
    return components[uf.find(vertices[0])]


def squared_distance(a, b):
    if len(a) != len(b):
        raise ValueError("Coordinate lengths differ")
    return sum(((x-y)**2 for x, y in zip(a, b)), Q(0))


def breakpoints(a, b):
    """All possible chamber changes, including ties; exact rational output."""
    points = {Q(0), Q(1)}
    for i, j in combinations(range(len(a)), 2):
        x, y = a[i] - a[j], b[i] - b[j]
        if x != y:
            s = x / (x-y)
            if 0 < s < 1:
                points.add(s)
    return sorted(points)


def geodesic(t, r):
    cert = recognize([t, r])
    if not cert["success"]:
        return {"status": "outside common-apartment class",
                "score": cert["score"], "bound": cert["bound"],
                "maximizer_edges": cert["edges"]}
    a, b = cert["times"]
    pts = breakpoints(a, b)
    return {"status": "exact", "edges": cert["edges"],
            "squared_distance": str(squared_distance(a, b)),
            "distance": "sqrt(squared_distance)",
            "start_times": list(map(str, a)), "end_times": list(map(str, b)),
            "breakpoints": list(map(str, pts)),
            "trees": [encode(reconstruct(cert["vertices"], cert["edges"],
                         [(1-s)*x+s*y for x, y in zip(a,b)])) for s in pts]}


if __name__ == "__main__":
    data = json.load(sys.stdin)
    print(json.dumps(geodesic(parse(data[0]), parse(data[1])), indent=2))
