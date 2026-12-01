#!/usr/bin/env python3
"""Elementary exact quartet oracle for undirected binary networks.

Only the Python standard library is required. Graphs are adjacency lists on
0,...,N-1. No branch lengths, rooting, or inheritance probabilities are used.
The generator table is eager: the all-quartet loop performs no graph searches.
"""
from __future__ import annotations

import argparse
from collections import deque
from itertools import combinations, permutations, product
import json
import sys

PERMS = tuple(permutations(range(4)))
PERM_INDEX = {p: i for i, p in enumerate(PERMS)}
PAIRINGS = ((0, 1, 2, 3), (0, 2, 1, 3), (0, 3, 1, 2))


def adjacency(n, edges):
    g = [set() for _ in range(n)]
    for u, v in edges:
        if not (0 <= u < n and 0 <= v < n) or u == v:
            raise ValueError("Edges must have distinct endpoints in 0,...,N-1")
        if v in g[u]:
            raise ValueError("Input graph must be simple")
        g[u].add(v)
        g[v].add(u)
    return g


def reachable(g, start, target, allowed=None):
    if allowed is not None and (start not in allowed or target not in allowed):
        return False
    seen, todo = {start}, [start]
    for u in todo:
        if u == target:
            return True
        for v in g[u]:
            if v not in seen and (allowed is None or v in allowed):
                seen.add(v)
                todo.append(v)
    return False


def subset_witness(g, a, b, c, d):
    """Exact two-disjoint-path decision, with a partition witness when true."""
    positive, negative = {a, b}, {c, d}
    if positive & negative:
        return None
    free = sorted(set(range(len(g))) - positive - negative)
    all_vertices = set(range(len(g)))
    for bits in range(1 << len(free)):
        s = positive | {v for i, v in enumerate(free) if bits >> i & 1}
        if reachable(g, a, b, s) and reachable(g, c, d, all_vertices - s):
            return sorted(s)
    return None


def kernel_mask(g, marks):
    return sum(1 << i for i, pairing in enumerate(PAIRINGS)
               if subset_witness(g, *(marks[j] for j in pairing)) is not None)


def bridges(g):
    """Iterative Tarjan DFS, including a connectedness check."""
    n = len(g)
    if not n:
        raise ValueError("The input graph is empty")
    tin, low, parent = [-1] * n, [0] * n, [-1] * n
    time, found = 1, set()
    tin[0] = low[0] = 0
    stack = [(0, iter(g[0]))]
    while stack:
        u, children = stack[-1]
        try:
            v = next(children)
        except StopIteration:
            stack.pop()
            if parent[u] != -1:
                p = parent[u]
                low[p] = min(low[p], low[u])
                if low[u] > tin[p]:
                    found.add(tuple(sorted((p, u))))
            continue
        if v == parent[u]:
            continue
        if tin[v] != -1:
            low[u] = min(low[u], tin[v])
        else:
            parent[v] = u
            tin[v] = low[v] = time
            time += 1
            stack.append((v, iter(g[v])))
    if -1 in tin:
        raise ValueError("The input graph must be connected")
    return found


class BlobTable:
    """The graph is fixed; four marks vary along oriented generator sides."""
    def __init__(self, vertices, g):
        self.vertices = set(vertices)
        self.local = {u: sorted(g[u] & self.vertices) for u in vertices}
        self.rank = sum(map(len, self.local.values())) // 2 - len(vertices) + 1
        self.branch = sorted(u for u in vertices if len(self.local[u]) == 3)
        if any(len(self.local[u]) not in (2, 3) for u in vertices):
            raise ValueError("A nontrivial blob must have internal degrees 2 and 3")
        self.ports = {}
        self.entries = 0
        self.max_kernel = 0
        if not self.branch:
            self.kind = "cycle"
            start = min(vertices)
            previous, current = start, self.local[start][0]
            order = [start]
            while current != start:
                order.append(current)
                nxt = next(v for v in self.local[current] if v != previous)
                previous, current = current, nxt
            if len(order) != len(vertices):
                raise ValueError("The degree-two blob is not one cycle")
            self.ports = {u: i for i, u in enumerate(order)}
            self.table = []
            for perm in PERMS:
                small = [set() for _ in range(4)]
                for x, y in zip(perm, perm[1:] + perm[:1]):
                    small[x].add(y)
                    small[y].add(x)
                self.table.append(kernel_mask(small, range(4)))
            self.entries, self.max_kernel = 24, 4
            return
        self.kind = "generator"
        branch_index = {u: i for i, u in enumerate(self.branch)}
        visited, self.sides = set(), []
        for start in self.branch:
            for neighbor in self.local[start]:
                if tuple(sorted((start, neighbor))) in visited:
                    continue
                path, previous, current = [start], start, neighbor
                visited.add(tuple(sorted((previous, current))))
                while current not in branch_index:
                    path.append(current)
                    nxt = next(v for v in self.local[current] if v != previous)
                    previous, current = current, nxt
                    visited.add(tuple(sorted((previous, current))))
                path.append(current)
                side = len(self.sides)
                self.sides.append((branch_index[start], branch_index[current]))
                for rank, vertex in enumerate(path[1:-1]):
                    self.ports[vertex] = (side, rank)
        b = len(self.branch)
        if b + 2 != 2 * self.rank or len(self.sides) != 3 * self.rank - 3:
            raise AssertionError("Generator count identity failed")
        s = len(self.sides)
        self.table = [None] * (24 * s ** 4)
        for assignment in product(range(s), repeat=4):
            for perm in PERMS:
                # One global permutation gives the within-side orders. Keeping
                # only nondecreasing side IDs removes redundant encodings.
                if [assignment[i] for i in perm] != sorted(assignment):
                    continue
                small = self.make_kernel(assignment, perm)
                self.table[self.index(assignment, perm)] = kernel_mask(small, range(b, b + 4))
                self.entries += 1
                self.max_kernel = max(self.max_kernel, len(small))

    def index(self, assignment, perm):
        s = len(self.sides)
        value = 0
        for x in assignment:
            value = value * s + x
        return 24 * value + PERM_INDEX[tuple(perm)]

    def make_kernel(self, assignment, perm):
        b = len(self.branch)
        g = [set() for _ in range(b + 4)]
        for side, (u, v) in enumerate(self.sides):
            path = [u] + [b + i for i in perm if assignment[i] == side] + [v]
            for x, y in zip(path, path[1:]):
                if x != y:  # Parallel edges and loops do not change connectivity.
                    g[x].add(y)
                    g[y].add(x)
        return g

    def query(self, marks):
        if len(set(marks)) != 4:
            raise ValueError("A central star requires four distinct ports")
        if self.kind == "cycle":
            perm = tuple(sorted(range(4), key=lambda i: self.ports[marks[i]]))
            return self.table[PERM_INDEX[perm]]
        coords = [self.ports[u] for u in marks]
        assignment = tuple(x[0] for x in coords)
        perm = tuple(sorted(range(4), key=lambda i: coords[i]))
        answer = self.table[self.index(assignment, perm)]
        if answer is None:
            raise AssertionError("Missing canonical signature")
        return answer


class QuartetOracle:
    def __init__(self, g, taxa=None, max_level=None):
        g = [set(neighbors) for neighbors in g]
        for u, neighbors in enumerate(g):
            if any(not isinstance(v, int) or not 0 <= v < len(g) or v == u or u not in g[v]
                   for v in neighbors):
                raise ValueError("Adjacency must describe a simple undirected graph on 0,...,N-1")
        self.g = g
        if any(len(neighbors) not in (1, 3) for neighbors in g):
            raise ValueError("Input vertices must have degree one or three")
        leaves = {u for u in range(len(g)) if len(g[u]) == 1}
        self.taxa = sorted(leaves if taxa is None else taxa)
        if set(self.taxa) != leaves or len(self.taxa) != len(leaves):
            raise ValueError("Taxa must be exactly the distinct degree-one vertices")
        if len(self.taxa) < 4:
            raise ValueError("At least four taxa are required")
        cut = bridges(g)
        component, parts = [-1] * len(g), []
        for start in range(len(g)):
            if component[start] != -1:
                continue
            label = len(parts)
            part = [start]
            component[start] = label
            for u in part:
                for v in g[u]:
                    if component[v] == -1 and tuple(sorted((u, v))) not in cut:
                        component[v] = label
                        part.append(v)
            parts.append(part)
        tree = [dict() for _ in parts]
        self.level = 0
        for part in parts:
            partset = set(part)
            mu = sum(len(g[u] & partset) for u in part) // 2 - len(part) + 1
            self.level = max(self.level, mu)
        if max_level is not None and self.level > max_level:
            raise ValueError("Input exceeds the requested level bound")
        for u, v in cut:
            tree[component[u]][component[v]] = u
            tree[component[v]][component[u]] = v
        marked = {component[u] for u in self.taxa}
        live = set(range(len(parts)))
        todo = deque(u for u in live if len(tree[u]) <= 1 and u not in marked)
        while todo:
            u = todo.popleft()
            if u not in live or u in marked or len(tree[u]) > 1:
                continue
            for v in list(tree[u]):
                del tree[v][u]
                if v not in marked and len(tree[v]) <= 1:
                    todo.append(v)
            tree[u].clear()
            live.remove(u)
        todo = deque(u for u in live if len(tree[u]) == 2 and u not in marked)
        while todo:
            u = todo.popleft()
            if u not in live or u in marked or len(tree[u]) != 2:
                continue
            v, w = tree[u]
            at_v, at_w = tree[v].pop(u), tree[w].pop(u)
            tree[v][w], tree[w][v] = at_v, at_w
            tree[u].clear()
            live.remove(u)
        old = sorted(live)
        new = {u: i for i, u in enumerate(old)}
        self.tree = [{new[v]: port for v, port in tree[u].items()} for u in old]
        self.leaf_node = {u: new[component[u]] for u in self.taxa}
        t = len(old)
        if t > 2 * len(self.taxa) - 2:
            raise AssertionError("The reduced leaf tree is too large")
        self.tables = {}
        for i, u in enumerate(old):
            if len(self.tree[i]) >= 4:
                self.tables[i] = BlobTable(parts[u], g)
        self.distance, self.first = [[0] * t for _ in old], [[-1] * t for _ in old]
        for start in range(t):
            seen, todo = {start}, [start]
            for u in todo:
                for v in self.tree[u]:
                    if v not in seen:
                        seen.add(v)
                        self.distance[start][v] = self.distance[start][u] + 1
                        self.first[start][v] = v if u == start else self.first[start][u]
                        todo.append(v)
        self.parent, self.depth = [-1] * t, [0] * t
        self.parent[0] = 0
        order = [0]
        for u in order:
            for v in self.tree[u]:
                if self.parent[v] == -1:
                    self.parent[v], self.depth[v] = u, self.depth[u] + 1
                    order.append(v)
        self.lca = [[0] * t for _ in old]
        for u in order:
            for v in order:
                if u == v:
                    self.lca[u][v] = u
                elif self.depth[u] >= self.depth[v]:
                    self.lca[u][v] = self.lca[self.parent[u]][v]
                else:
                    self.lca[u][v] = self.lca[u][self.parent[v]]

    def query(self, taxa):
        if len(taxa) != 4 or len(set(taxa)) != 4:
            raise ValueError("A query needs four distinct taxa")
        a, b, c, d = (self.leaf_node[u] for u in taxa)
        dist = self.distance
        sums = (dist[a][b] + dist[c][d], dist[a][c] + dist[b][d], dist[a][d] + dist[b][c])
        if len(set(sums)) != 1:
            low = min(sums)
            if sums.count(low) != 1:
                raise AssertionError("Invalid tree four-point distances")
            return 1 << sums.index(low)
        center = max((self.lca[a][b], self.lca[a][c], self.lca[b][c]), key=self.depth.__getitem__)
        marks = [self.tree[center][self.first[center][x]] for x in (a, b, c, d)]
        return self.tables[center].query(marks)

    def all_quartets(self):
        for taxa in combinations(self.taxa, 4):
            mask = self.query(taxa)
            for i, pairing in enumerate(PAIRINGS):
                if mask >> i & 1:
                    yield tuple(taxa[j] for j in pairing)

    def stats(self):
        return {"vertices": len(self.g), "taxa": len(self.taxa), "level": self.level,
                "reduced_tree_nodes": len(self.tree), "tabulated_blobs": len(self.tables),
                "signature_entries": sum(t.entries for t in self.tables.values()),
                "max_kernel_vertices": max((t.max_kernel for t in self.tables.values()), default=0)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", help="JSON with n_vertices, edges, and optional taxa")
    parser.add_argument("--max-level", type=int)
    args = parser.parse_args()
    data = json.load(open(args.input))
    oracle = QuartetOracle(adjacency(data["n_vertices"], data["edges"]), data.get("taxa"), args.max_level)
    json.dump({"statistics": oracle.stats(), "quartets": list(oracle.all_quartets())}, sys.stdout, indent=2)
    print()


if __name__ == "__main__":
    main()
