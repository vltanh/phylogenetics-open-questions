#!/usr/bin/env python3
"""Exact complete one-swap scores on a weighted tree (standard-library only).

This implements the paper's centroid aggregation, not its Lean source. Numbers
are fractions; running-time bounds count arithmetic and comparison operations,
not bit operations. JSON inputs may use integers or rational strings.
"""
from __future__ import annotations

import argparse
from collections import defaultdict
from fractions import Fraction as Q
from heapq import heapify, heappop, heappush
import json


class Tree:
    def __init__(self, n, edges):
        if type(n) is not int or n < 1 or len(edges) != n - 1:
            raise ValueError("a nonempty tree needs exactly n-1 edges")
        self.n = n
        self.adj = [[] for _ in range(n)]
        for a, b, raw in edges:
            w = Q(raw)
            if type(a) is not int or type(b) is not int or not (0 <= a < n and 0 <= b < n) or a == b or w < 0:
                raise ValueError("invalid nonnegative weighted edge")
            self.adj[a].append((b, w))
            self.adj[b].append((a, w))
        self.parent, self.order, self.depth = [-2] * n, [0], [Q(0)] * n
        self.parent[0] = -1
        self.parent_length = [Q(0)] * n
        for v in self.order:
            for u, w in self.adj[v]:
                if u == self.parent[v]:
                    continue
                if self.parent[u] != -2:
                    raise ValueError("input is not a tree")
                self.parent[u], self.parent_length[u] = v, w
                self.depth[u] = self.depth[v] + w
                self.order.append(u)
        if len(self.order) != n:
            raise ValueError("input is disconnected")

    def first_two(self, selected):
        """Two nearest DISTINCT facilities, with vertex-ID tie breaking."""
        best = [[] for _ in range(self.n)]
        queue = [(Q(0), m, m) for m in selected]
        heapify(queue)
        while queue:
            d, m, v = heappop(queue)
            if len(best[v]) == 2 or any(label == m for _, label in best[v]):
                continue
            best[v].append((d, m))
            for u, length in self.adj[v]:
                heappush(queue, (d + length, m, u))
        return best

    def singleton_costs(self, weights):
        """Weighted tree-distance sums by one postorder/preorder rerooting."""
        sub = weights.copy()
        for v in reversed(self.order[1:]):
            sub[self.parent[v]] += sub[v]
        costs = [Q(0)] * self.n
        costs[0] = sum((weights[v] * self.depth[v] for v in self.order), Q(0))
        for v in self.order[1:]:
            costs[v] = (costs[self.parent[v]] +
                        self.parent_length[v] * (sub[0] - 2 * sub[v]))
        return costs


class CentroidCones:
    """Evaluate sums of signed truncated-distance cones on fixed candidates."""
    def __init__(self, tree, candidates):
        self.tree = tree
        self.candidates = candidates
        self.paths = [[] for _ in range(tree.n)]
        self.components = {}
        removed = set()
        pending = [0]
        while pending:
            seed = pending.pop()
            parent, order = {seed: -1}, [seed]
            for v in order:
                for u, _ in tree.adj[v]:
                    if u not in removed and u != parent[v]:
                        parent[u] = v
                        order.append(u)
            size = {v: 1 for v in order}
            for v in reversed(order[1:]):
                size[parent[v]] += size[v]
            count = len(order)
            def largest(v):
                return max([count - size[v]] +
                           [size[u] for u, _ in tree.adj[v]
                            if u not in removed and parent.get(u) == v])
            c = min(order, key=lambda v: (largest(v), v))
            assert largest(c) <= count // 2
            self.components[c] = frozenset(order)
            removed.add(c)
            self.paths[c].append((c, Q(0), -1))
            for u, length in tree.adj[c]:
                if u in removed:
                    continue
                pending.append(u)
                stack = [(u, c, length)]
                while stack:
                    v, p, d = stack.pop()
                    self.paths[v].append((c, d, u))
                    for z, w in tree.adj[v]:
                        if z != p and z not in removed:
                            stack.append((z, v, d + w))
        self.queries = defaultdict(list)
        self.excluded_queries = defaultdict(list)
        for j, v in enumerate(candidates):
            for c, d, branch in self.paths[v]:
                self.queries[c].append((d, j))
                if branch != -1:
                    self.excluded_queries[c, branch].append((d, j))
        for group in (self.queries, self.excluded_queries):
            for events in group.values():
                events.sort()

    @staticmethod
    def _sweep(records, queries, ans, sign):
        """Sum w*(t-d)_+ at sorted d's, using suffix weight/moment."""
        records.sort()
        total_w = sum((w for t, w in records), Q(0))
        total_wt = sum((w * t for t, w in records), Q(0))
        i = 0
        for d, j in queries:
            while i < len(records) and records[i][0] <= d:
                t, w = records[i]
                total_w -= w
                total_wt -= w * t
                i += 1
            ans[j] += sign * (total_wt - d * total_w)

    def evaluate(self, records):
        """Records are (vertex, radius, signed weight), with no radius bound."""
        whole, excluded = defaultdict(list), defaultdict(list)
        for v, radius, weight in records:
            radius, weight = Q(radius), Q(weight)
            if weight == 0:
                continue
            for c, d, branch in self.paths[v]:
                item = (radius - d, weight)
                whole[c].append(item)
                if branch != -1:
                    excluded[c, branch].append(item)
        ans = [Q(0)] * len(self.candidates)
        for c, source in whole.items():
            self._sweep(source, self.queries.get(c, ()), ans, 1)
        for key, source in excluded.items():
            self._sweep(source, self.excluded_queries.get(key, ()), ans, -1)
        return ans


class SwapScores:
    def __init__(self, tree, demands, facilities, selected):
        self.tree = tree
        # Mark by vertex ID so even the singleton pass uses linear work.
        state = bytearray(tree.n)
        for v in facilities:
            if type(v) is not int or not 0 <= v < tree.n or state[v]:
                raise ValueError("invalid or duplicate facility")
            state[v] = 1
        for v in selected:
            if type(v) is not int or not 0 <= v < tree.n or state[v] != 1:
                raise ValueError("selected vertices must be distinct facilities")
            state[v] = 2
        self.facilities = [i for i, b in enumerate(state) if b]
        self.candidates = [i for i, b in enumerate(state) if b == 1]
        self.selected = [i for i, b in enumerate(state) if b == 2]
        if not self.selected:
            raise ValueError("select at least one facility")
        self.weights = [Q(0)] * tree.n
        for v, w in demands:
            if type(v) is not int or not 0 <= v < tree.n or Q(w) < 0:
                raise ValueError("invalid nonnegative demand")
            self.weights[v] += Q(w)
        self.active = [v for v in range(tree.n) if self.weights[v]]
        self.index = None
        if len(self.selected) == 1:
            self.singletons = tree.singleton_costs(self.weights)
            self.cost = self.singletons[self.selected[0]]
            return
        near = tree.first_two(self.selected)
        self.cost = sum((self.weights[v] * near[v][0][0] for v in self.active), Q(0))
        self.removal = {m: Q(0) for m in self.selected}
        self.colored = defaultdict(list)
        global_records = []
        for v in self.active:
            (r1, owner), (r2, _) = near[v]
            w = self.weights[v]
            global_records.append((v, r1, w))
            self.removal[owner] += w * (r2 - r1)
            # H_owner,r1 - H_owner,r2.
            self.colored[owner].extend(((v, r1, w), (v, r2, -w)))
        self.index = CentroidCones(tree, self.candidates)
        self.insertion = self.index.evaluate(global_records)

    def rows(self):
        """Yield (removed facility, complete exact delta row) without kF storage."""
        if len(self.selected) == 1:
            yield self.selected[0], [self.singletons[f] - self.cost for f in self.candidates]
            return
        for m in self.selected:
            correction = self.index.evaluate(self.colored[m])
            yield m, [self.removal[m] - g + h for g, h in zip(self.insertion, correction)]

    def best(self):
        """Lexicographically first (delta, removed, inserted); None if no move."""
        answer = None
        for m, row in self.rows():
            for f, delta in zip(self.candidates, row):
                item = (delta, m, f)
                if answer is None or item < answer:
                    answer = item
        return answer


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", help="JSON tree, demands, facilities and selected")
    parser.add_argument("--table", action="store_true", help="include every swap score")
    args = parser.parse_args()
    with open(args.input) as fh:
        raw = json.load(fh, parse_float=Q)
    obj = SwapScores(Tree(raw["n"], raw["edges"]), raw["demands"],
                     raw["facilities"], raw["selected"])
    best = obj.best()
    result = {"cost": str(obj.cost), "best": None if best is None else
              {"delta": str(best[0]), "remove": best[1], "insert": best[2]},
              "improves": best is not None and best[0] < 0}
    if args.table:
        result["scores"] = [{"remove": m, "insert": f, "delta": str(delta)}
                            for m, row in obj.rows()
                            for f, delta in zip(obj.candidates, row)]
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
