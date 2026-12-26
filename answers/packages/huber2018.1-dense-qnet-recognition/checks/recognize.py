#!/usr/bin/env python3
"""Dense unrooted binary level-1 qnet recognition (exact, triangle preserving).

Input JSON: {"taxa": [0,...,n-1], "qnets": [{"leaves": [a,b,c,d],
"kind": "split", "pairs": [[a,b],[c,d]], "cycles": [false,true]}, ...]}.
A cycle record instead has kind="cycle", order=[a,b,c,d].
The output is a decorated blob tree and its literal cactus expansion, or reject.
All costs below count set membership/array accesses in the word RAM model.
"""
from __future__ import annotations
import argparse
import itertools as it
import json
from math import comb
from collections import deque


def cycle(order):
    order = tuple(order)
    candidates = []
    for seq in (order, tuple(reversed(order))):
        candidates += [seq[k:] + seq[:k] for k in range(4)]
    return ("C", min(candidates))


def split(a, b, c, d, left=False, right=False):
    p, q = tuple(sorted((a, b))), tuple(sorted((c, d)))
    if p > q:
        p, q, left, right = q, p, right, left
    return ("S", p, q, bool(left), bool(right))


def cut(q, a, b):
    return q[0] == "S" and tuple(sorted((a, b))) in q[1:3]


def triangle(q, triple):
    if q[0] == "C":
        return True
    triple = set(triple)
    for pair, flag in ((q[1], q[3]), (q[2], q[4])):
        if set(pair) <= triple:
            return flag
    raise ValueError("triple not contained in qnet")


class Reject(ValueError):
    pass


class DecoratedTree:
    def __init__(self, taxa, clusters):
        self.taxa = tuple(taxa)
        self.anchor = taxa[0]
        self.clusters = sorted(clusters, key=lambda c: (len(c), tuple(sorted(c))))
        self.nodes = list(range(len(self.clusters)))
        self.cindex = {c: i for i, c in enumerate(self.clusters)}
        self.root = self.cindex[frozenset(taxa[1:])]
        self.labels = {next(iter(c)): i for i, c in enumerate(self.clusters) if len(c) == 1}
        self.labels[self.anchor] = len(self.nodes)
        self.nodes.append(self.labels[self.anchor])
        self.adj = {v: set() for v in self.nodes}
        for i, c in enumerate(self.clusters):
            if i == self.root:
                continue
            supers = [d for d in self.clusters if c < d]
            par = self.cindex[min(supers, key=len)]
            self.adj[i].add(par)
            self.adj[par].add(i)
        self.adj[self.root].add(self.labels[self.anchor])
        self.adj[self.labels[self.anchor]].add(self.root)
        self.cyclic = {v: False for v in self.nodes}
        self.orders = {}
        self._preprocess()

    def _preprocess(self):
        self.parent = {self.root: self.root}
        self.depth = {self.root: 0}
        queue = [self.root]
        for v in queue:
            for u in self.adj[v]:
                if u not in self.parent:
                    self.parent[u] = v
                    self.depth[u] = self.depth[v] + 1
                    queue.append(u)
        self.lca = {}
        # O(n^3), independent of quartet validation.
        for a in self.taxa:
            for b in self.taxa:
                u, v = self.labels[a], self.labels[b]
                while self.depth[u] > self.depth[v]:
                    u = self.parent[u]
                while self.depth[v] > self.depth[u]:
                    v = self.parent[v]
                while u != v:
                    u, v = self.parent[u], self.parent[v]
                self.lca[a, b] = u
        # O(n^2): identify each leaf's incident direction at every vertex.
        self.port = {}
        invlabels = {v: x for x, v in self.labels.items()}
        for v in self.nodes:
            for u in self.adj[v]:
                todo = [(u, v)]
                for z, par in todo:
                    if z in invlabels:
                        self.port[v, invlabels[z]] = u
                    todo += [(w, z) for w in self.adj[z] if w != par]

    def median(self, a, b, c):
        return max((self.lca[a, b], self.lca[a, c], self.lca[b, c]),
                   key=self.depth.__getitem__)

    def qnet(self, leaves):
        a, b, c, d = tuple(leaves)
        m = self.median(a, b, c)
        if all(self.median(*t) == m for t in it.combinations(leaves, 3)):
            if not self.cyclic[m]:
                raise Reject("four-way vertex is not a cycle")
            # The stored indices make this a sort of four entries, hence O(1).
            pos = self.positions[m]
            return cycle(sorted(leaves, key=lambda x: pos[self.port[m, x]]))
        for x, y, z, w in ((a, b, c, d), (a, c, b, d), (a, d, b, c)):
            u, v = self.median(x, y, z), self.median(x, z, w)
            if u != v and u == self.median(x, y, w) and v == self.median(y, z, w):
                return split(x, y, z, w, self.cyclic[u], self.cyclic[v])
        raise Reject("invalid median pattern")

    def expand(self):
        """Literal binary cactus: replace each flagged vertex by its cycle."""
        edges = set()
        endpoint = {}
        names = {}
        for v in self.nodes:
            if self.cyclic[v]:
                order = self.orders[v]
                for i, u in enumerate(order):
                    endpoint[v, u] = f"v{v}p{i}"
                for i, u in enumerate(order):
                    w = order[(i + 1) % len(order)]
                    edges.add(tuple(sorted((endpoint[v, u], endpoint[v, w]))))
            else:
                for u in self.adj[v]:
                    endpoint[v, u] = f"v{v}"
        for v in self.nodes:
            for u in self.adj[v]:
                edges.add(tuple(sorted((endpoint[v, u], endpoint[u, v]))))
        for x, v in self.labels.items():
            names[x] = f"v{v}"
        return names, sorted(edges)

    def as_json(self):
        labels, edges = self.expand()
        return {"status": "accept", "taxa": self.taxa,
                "clusters": [sorted(c) for c in self.clusters],
                "cycle_vertices": {str(v): self.orders[v] for v in self.orders},
                "leaf_vertices": labels, "edges": edges}


def recognize(taxa, table):
    if any(type(x) is not int for x in taxa):
        raise Reject("taxon labels must be integers")
    taxa = tuple(sorted(taxa))
    n = len(taxa)
    if n < 4 or len(set(taxa)) != n:
        raise Reject("need at least four distinct labels")
    universe_set = set(taxa)
    if len(table) != comb(n, 4) or any(len(s) != 4 or tuple(sorted(set(s))) != s
                                      or not set(s) <= universe_set for s in table):
        raise Reject("input must contain exactly one qnet on every four-set")
    # Check encoding even when called directly rather than through the CLI.
    for support, q in table.items():
        if not isinstance(q, tuple) or not q:
            raise Reject("malformed qnet record")
        if q[0] == "C":
            if len(q) != 2 or not isinstance(q[1], tuple):
                raise Reject("malformed cycle record")
            if tuple(sorted(q[1])) != support or q != cycle(q[1]):
                raise Reject("malformed cycle")
        elif q[0] == "S":
            if (len(q) != 5 or any(type(v) is not bool for v in q[3:])
                    or any(not isinstance(pair, tuple) or len(pair) != 2 for pair in q[1:3])):
                raise Reject("malformed split record")
            if tuple(sorted(q[1] + q[2])) != support or q != split(*q[1], *q[2], q[3], q[4]):
                raise Reject("malformed split qnet")
        else:
            raise Reject("unknown qnet kind")
    r, rest = taxa[0], taxa[1:]
    universe = frozenset(rest)
    clusters = {frozenset([a]) for a in rest} | {universe}
    for a, b in it.combinations(rest, 2):
        c = frozenset([a, b] + [x for x in rest if x not in (a, b)
                              and not cut(table[tuple(sorted((r, a, b, x)))], a, b)])
        clusters.add(c)
        # A reduced rooted hierarchy has at most 2m-1 clusters.
        if len(clusters) > 2 * len(rest) - 1:
            raise Reject("too many anchored clusters")
    for a, b in it.combinations(clusters, 2):
        if a & b and not (a <= b or b <= a):
            raise Reject("anchored clusters are not laminar")
    tree = DecoratedTree(taxa, clusters)
    for v in tree.nodes:
        if len(tree.adj[v]) == 1:
            continue
        ports = sorted(tree.adj[v])
        representatives = {u: min(x for x in taxa if tree.port[v, x] == u) for u in ports}
        reps = sorted(representatives.values())
        rev = {x: u for u, x in representatives.items()}
        triple = tuple(reps[:3])
        fourth = next(x for x in taxa if x not in triple)
        is_cycle = triangle(table[tuple(sorted(triple + (fourth,)))], triple)
        if len(ports) >= 4 and not is_cycle:
            raise Reject("high-degree vertex has tree-type trinet")
        tree.cyclic[v] = is_cycle
        if not is_cycle:
            continue
        if len(ports) == 3:
            tree.orders[v] = ports
            continue
        anchor, others = reps[0], reps[1:]

        def middle(a, b, c):
            q = table[tuple(sorted((anchor, a, b, c)))]
            if q[0] != "C":
                raise Reject("expected four-cycle on distinct blob ports")
            order = q[1]
            return order[(order.index(anchor) + 2) % 4]

        # Endpoints of a total betweenness order, under the compatible promise.
        left, right = others[:2]
        for x in others[2:]:
            mid = middle(left, right, x)
            if mid == left:
                left = x
            elif mid == right:
                right = x
        rank = {left: 0}
        for a in others:
            if a != left:
                rank[a] = 1 + sum(middle(left, b, a) == b
                                  for b in others if b not in (left, a))
        if sorted(rank.values()) != list(range(len(others))):
            raise Reject("inconsistent cyclic ranks")
        tree.orders[v] = [rev[anchor]] + [rev[a] for a in sorted(others, key=rank.__getitem__)]
    tree.positions = {v: {u: i for i, u in enumerate(order)} for v, order in tree.orders.items()}
    for leaves, q in table.items():
        if tree.qnet(leaves) != q:
            raise Reject("candidate fails qnet validation on " + repr(leaves))
    return tree


def from_json(data):
    table = {}
    for record in data["qnets"]:
        key = tuple(sorted(record["leaves"]))
        if key in table:
            raise Reject("duplicate support")
        if record["kind"] == "cycle":
            table[key] = cycle(record["order"])
        elif record["kind"] == "split":
            p, q = record["pairs"]
            flags = record.get("cycles", [False, False])
            if len(flags) != 2 or any(type(flag) is not bool for flag in flags):
                raise Reject("triangle flags must be two JSON booleans")
            if len(p) != 2 or len(q) != 2:
                raise Reject("split pairs must have two labels each")
            table[key] = split(*p, *q, *flags)
        else:
            raise Reject("unknown kind")
    return data["taxa"], table


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", help="JSON qnet table")
    args = parser.parse_args()
    try:
        taxa, table = from_json(json.load(open(args.input)))
        print(json.dumps(recognize(taxa, table).as_json(), indent=2))
    except (Reject, KeyError, TypeError, IndexError) as error:
        print(json.dumps({"status": "reject", "reason": str(error)}, indent=2))
