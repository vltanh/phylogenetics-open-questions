#!/usr/bin/env python3
"""Wu--Zhang vertex-map reconciliations, streamed as parent records and one edit.

Only Python's standard library is required.  The segment tree searches a suffix
for its first key at most the current residual budget; changing the budget never
rewrites keys.  This is an independently checked prototype, not extracted Lean.
"""
from __future__ import annotations

import argparse
from itertools import product
import json
from typing import Iterator


class Tree:
    def __init__(self, data):
        self.parent, self.children, self.label, self.end = [], [], [], []
        def add(x, p):
            u = len(self.parent)
            self.parent.append(p)
            self.children.append(())
            self.label.append(None)
            self.end.append(0)
            if isinstance(x, str):
                self.label[u] = x
            else:
                if not isinstance(x, list) or len(x) != 2:
                    raise ValueError("Every internal node must have exactly two children")
                self.children[u] = tuple(add(y, u) for y in x)
            self.end[u] = len(self.parent)
            return u
        add(data, None)
        self.n = len(self.parent)
        self.internal = [u for u in range(self.n) if self.children[u]]
        self.depth = [0] * self.n
        for u in range(1, self.n):
            self.depth[u] = self.depth[self.parent[u]] + 1

    def ancestor(self, a, b):
        return a <= b < self.end[a]

    def prepare_lca(self):
        self.ancestors = [[u if p is None else p for u,p in enumerate(self.parent)]]
        for _ in range(1, max(1,self.n.bit_length())):
            prev = self.ancestors[-1]
            self.ancestors.append([prev[prev[u]] for u in range(self.n)])

    def lca(self, a, b):
        if self.ancestor(a,b):
            return a
        for row in reversed(self.ancestors):
            if not self.ancestor(row[a],b):
                a=row[a]
        return self.parent[a]


class MinIndex:
    """Segment minima. None is +infinity; there is no budget-dependent update."""
    def __init__(self, keys):
        self.size = 1
        while self.size < len(keys):
            self.size *= 2
        self.data = [None] * (2 * self.size)
        self.data[self.size:self.size + len(keys)] = keys
        self.refreshes = self.queries = self.nodes_examined = 0
        for p in range(self.size - 1, 0, -1):
            self.data[p] = self.minimum(self.data[2*p], self.data[2*p+1])

    @staticmethod
    def minimum(a, b):
        return b if a is None else a if b is None else min(a, b)

    def set(self, i, key):
        self.refreshes += 1
        p = self.size + i
        self.data[p] = key
        p //= 2
        while p:
            self.data[p] = self.minimum(self.data[2*p], self.data[2*p+1])
            p //= 2

    def first(self, lower, budget):
        self.queries += 1
        def rec(p, lo, hi):
            self.nodes_examined += 1
            if hi <= lower or self.data[p] is None or self.data[p] > budget:
                return None
            if hi - lo == 1:
                return lo
            mid = (lo + hi) // 2
            ans = rec(2*p, lo, mid)
            return ans if ans is not None else rec(2*p+1, mid, hi)
        return rec(1, 0, self.size)


class Enumerator:
    def __init__(self, species, gene, extra=0, weights=None):
        self.s, self.g = Tree(species), Tree(gene)
        s, g = self.s, self.g
        s.prepare_lca()
        leaves = [s.label[v] for v in range(s.n) if not s.children[v]]
        if len(set(leaves)) != len(leaves):
            raise ValueError("Species labels must be unique")
        lookup = {s.label[v]:v for v in range(s.n) if not s.children[v]}
        self.f = [None] * g.n
        for v in range(g.n-1, -1, -1):
            if g.children[v]:
                a,b = g.children[v]
                self.f[v] = s.lca(self.f[a], self.f[b])
            else:
                if g.label[v] not in lookup:
                    raise ValueError("Every gene label must occur in the species tree")
                self.f[v] = lookup[g.label[v]]
        self.minimum_map = tuple(self.f)
        self.weights = [1] * g.n if weights is None else list(weights)
        if len(self.weights) != g.n or any(type(w) is not int or w < 0 for w in self.weights):
            raise ValueError("Weights must be nonnegative integers, one per gene vertex")
        if type(extra) is not int or extra < 0:
            raise ValueError("extra must be a nonnegative integer")
        self.dup = [self.duplication(v) for v in range(g.n)]
        self.cost = sum(self.weights[v] * self.dup[v] for v in g.internal)
        self.minimum_cost = self.cost
        self.bound = self.cost + extra
        self.index = MinIndex([self.key(v) for v in range(g.n)])
        self.outputs = self.descents = self.ascents = 0
        self.maximum_stack = 0

    def duplication(self, v, mapping=None, override=None):
        g, s = self.g, self.s
        f = self.f if mapping is None else mapping
        def image(x):
            return override[1] if override is not None and x == override[0] else f[x]
        if not g.children[v]:
            return False
        if not s.children[image(v)]:
            return True
        a, b = (image(x) for x in g.children[v])
        l, r = s.children[image(v)]
        return not ((s.ancestor(l,a) and s.ancestor(r,b)) or
                    (s.ancestor(r,a) and s.ancestor(l,b)))

    def key(self, v):
        g, s, f = self.g, self.s, self.f
        if not g.children[v] or s.parent[f[v]] is None:
            return None
        p = g.parent[v]
        if p is not None and f[v] == f[p]:
            return None
        override = (v, s.parent[f[v]])
        ans = self.weights[v] * (self.duplication(v,override=override)-self.dup[v])
        if p is not None:
            ans += self.weights[p] * (self.duplication(p,override=override)-self.dup[p])
        return ans

    def affected(self, v):
        g = self.g
        ans = {v, *g.children[v]}
        p = g.parent[v]
        if p is not None:
            ans.add(p)
            ans.update(g.children[p])
        assert len(ans) <= 5
        return ans

    def refresh(self, v):
        for x in self.affected(v):
            self.index.set(x, self.key(x))

    def apply(self, v):
        p = self.g.parent[v]
        old = (v, self.f[v], self.dup[v], None if p is None else self.dup[p], self.cost)
        inc = self.key(v)
        assert inc is not None
        self.f[v] = self.s.parent[self.f[v]]
        self.dup[v] = self.duplication(v)
        if p is not None:
            self.dup[p] = self.duplication(p)
        self.cost += inc
        self.refresh(v)
        self.descents += 1
        return old

    def undo(self, old):
        v, image, dv, dp, cost = old
        self.f[v], self.dup[v], self.cost = image, dv, cost
        p = self.g.parent[v]
        if p is not None:
            self.dup[p] = dp
        self.refresh(v)
        self.ascents += 1

    def records(self) -> Iterator[dict]:
        # A frame stores next sibling cursor, its output ID, and incoming undo.
        stack = [[0, 0, None]]
        self.outputs = 1
        yield {"id":0, "parent":None, "mapping":list(self.f), "cost":self.cost}
        while stack:
            self.maximum_stack = max(self.maximum_stack, len(stack))
            cursor, parent_id, old = stack[-1]
            v = self.index.first(cursor, self.bound - self.cost)
            if v is None:
                stack.pop()
                if old is not None:
                    self.undo(old)
                continue
            stack[-1][0] = v + 1
            old = self.apply(v)
            identifier = self.outputs
            self.outputs += 1
            stack.append([v, identifier, old])
            yield {"id":identifier, "parent":parent_id,
                   "vertex":v, "image":self.f[v], "cost":self.cost}

    def stats(self):
        return {"outputs":self.outputs, "descents":self.descents,
                "ascents":self.ascents, "successor_queries":self.index.queries,
                "point_refreshes":self.index.refreshes,
                "segment_nodes_examined":self.index.nodes_examined,
                "maximum_stack":self.maximum_stack,
                "boundary_states_constructed":0}


def decode(records):
    """Reference decoder uses O(m) per record, outside succinct complexity."""
    maps = []
    for r in records:
        if r["parent"] is None:
            f = list(r["mapping"])
        else:
            f = list(maps[r["parent"]])
            f[r["vertex"]] = r["image"]
        maps.append(tuple(f))
    return maps


def brute_maps(e):
    """Independent Cartesian-product reference: all images then global validity."""
    g, s = e.g, e.s
    for vals in product(range(s.n), repeat=len(g.internal)):
        f = list(e.minimum_map)
        for v, x in zip(g.internal, vals):
            f[v] = x
        if all(s.ancestor(f[p], f[v]) for v,p in enumerate(g.parent) if p is not None):
            cost = sum(e.weights[v] * e.duplication(v, f) for v in g.internal)
            if cost <= e.bound:
                yield tuple(f), cost


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--species", required=True, help='binary JSON, e.g. [["A","B"],"C"]')
    p.add_argument("--gene", required=True, help="binary JSON; repeated leaf labels permitted")
    p.add_argument("--extra", type=int, default=0)
    p.add_argument("--weights", help="JSON array of nonnegative integer weights in gene preorder")
    p.add_argument("--full", action="store_true", help="decode and print full maps (O(m) per output)")
    args = p.parse_args()
    e = Enumerator(json.loads(args.species), json.loads(args.gene), args.extra,
                   None if args.weights is None else json.loads(args.weights))
    if args.full:
        for f in decode(list(e.records())):
            print(json.dumps({"mapping":f}))
    else:
        for record in e.records():
            print(json.dumps(record))
    print(json.dumps({"stats":e.stats()}))


if __name__ == "__main__":
    main()
