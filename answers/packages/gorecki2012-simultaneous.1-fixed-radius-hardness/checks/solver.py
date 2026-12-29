#!/usr/bin/env python3
"""Literal trees, edge rootings and NNI balls for the fixed-radius reduction.

Leaves are distinct graph vertices even when their species labels agree.
The checker deliberately roots every edge; it does not use the root-lock lemma.
"""
from __future__ import annotations

from dataclasses import dataclass
from functools import lru_cache
from itertools import combinations


def canon(t):
    if isinstance(t, int):
        return t
    a, b = map(canon, t)
    return tuple(sorted((a, b), key=repr))


@lru_cache(None)
def rooted_trees(labels):
    labels = tuple(labels)
    if len(labels) == 1:
        return (labels[0],)
    out = []
    rest = labels[1:]
    for size in range(len(rest)):
        for extra in combinations(rest, size):
            left = (labels[0],) + extra
            right = tuple(x for x in rest if x not in extra)
            for a in rooted_trees(left):
                for b in rooted_trees(right):
                    out.append(canon((a, b)))
    return tuple(out)


def leaf_labels(t):
    if isinstance(t, int):
        return (t,)
    return leaf_labels(t[0]) + leaf_labels(t[1])


def addresses(species):
    result = {}
    def visit(t, path):
        if isinstance(t, int):
            result[t] = path
        else:
            visit(t[0], path + (0,))
            visit(t[1], path + (1,))
    visit(species, ())
    return result


def lcp(a, b):
    k = 0
    while k < min(len(a), len(b)) and a[k] == b[k]:
        k += 1
    return a[:k]


def rooted_counts(gene, species_addresses):
    if isinstance(gene, int):
        return species_addresses[gene], 0, 0
    a, da, la = rooted_counts(gene[0], species_addresses)
    b, db, lb = rooted_counts(gene[1], species_addresses)
    c = lcp(a, b)
    d = int(c == a or c == b)
    losses = len(a) + len(b) - 2 * len(c) - 2 * (1-d)
    assert losses >= 0
    return c, da + db + d, la + lb + losses


def rooted_score(gene, species_addresses, d=1, l=1):
    _, nd, nl = rooted_counts(gene, species_addresses)
    return d * nd + l * nl


def amplify(gene, copies):
    assert copies >= 2
    t = gene
    for _ in range(copies - 1):
        t = (gene, t)
    return t


@dataclass
class GraphTree:
    adjacency: dict[int, set[int]]
    labels: dict[int, int]

    @classmethod
    def from_rooted(cls, t):
        adj, labels = {}, {}
        def build(q):
            v = len(adj)
            adj[v] = set()
            if isinstance(q, int):
                labels[v] = q
            else:
                for child in q:
                    w = build(child)
                    adj[v].add(w)
                    adj[w].add(v)
            return v
        root = build(t)
        a, b = adj[root]
        adj[a].remove(root)
        adj[b].remove(root)
        adj[a].add(b)
        adj[b].add(a)
        del adj[root]
        result = cls(adj, labels)
        result.validate()
        return result

    def validate(self):
        assert sum(map(len, self.adjacency.values())) == 2*(len(self.adjacency)-1)
        for v, ns in self.adjacency.items():
            assert len(ns) == (1 if v in self.labels else 3)
            assert all(v in self.adjacency[w] for w in ns)
        seen, todo = set(), [next(iter(self.adjacency))]
        while todo:
            v = todo.pop()
            if v not in seen:
                seen.add(v)
                todo.extend(self.adjacency[v] - seen)
        assert seen == set(self.adjacency)

    def edges(self):
        return tuple((a, b) for a in self.adjacency for b in self.adjacency[a] if a < b)

    def orient(self, a, parent, occurrences=False):
        if a in self.labels:
            return a if occurrences else self.labels[a]
        ns = self.adjacency[a] - {parent}
        assert len(ns) == 2
        return canon(tuple(self.orient(b, a, occurrences) for b in ns))

    def rootings(self):
        return tuple(canon((self.orient(a, b), self.orient(b, a))) for a, b in self.edges())

    def key(self):
        # A fixed occurrence leaf chooses a root edge, so occurrence labels never merge.
        a = min(self.labels)
        b = next(iter(self.adjacency[a]))
        return repr(canon((a, self.orient(b, a, occurrences=True))))

    def neighbors(self):
        for a, b in self.edges():
            if a in self.labels or b in self.labels:
                continue
            xs, ys = sorted(self.adjacency[a] - {b}), sorted(self.adjacency[b] - {a})
            x = xs[0]
            for y in ys:
                adj = {v: set(ns) for v, ns in self.adjacency.items()}
                adj[a].remove(x); adj[x].remove(a)
                adj[b].remove(y); adj[y].remove(b)
                adj[a].add(y); adj[y].add(a)
                adj[b].add(x); adj[x].add(b)
                out = GraphTree(adj, dict(self.labels))
                out.validate()
                yield out

    def ball(self, k):
        seen = {self.key(): self}
        frontier = [self]
        for _ in range(k):
            nxt = []
            for t in frontier:
                for q in t.neighbors():
                    key = q.key()
                    if key not in seen:
                        seen[key] = q
                        nxt.append(q)
            frontier = nxt
        return tuple(seen.values())

    def score(self, species_addresses, d=1, l=1):
        return min(rooted_score(t, species_addresses, d, l) for t in self.rootings())

    def corrected_score(self, species_addresses, k, d=1, l=1):
        return min(t.score(species_addresses, d, l) for t in self.ball(k))


def reduction_parameters(species_count, family_count, correction_budget):
    bound = 3 * (2 * species_count - 1)
    error = family_count * correction_budget * bound
    copies = error + 2
    offset = family_count * (copies - 1)
    return {"B": bound, "E": error, "R": copies, "A": offset}


def reduce_instance(forest, species_count, correction_budget, threshold):
    p = reduction_parameters(species_count, len(forest), correction_budget)
    return ([GraphTree.from_rooted(amplify(g, p['R'])) for g in forest],
            p['R'] * threshold + p['A'], p)
