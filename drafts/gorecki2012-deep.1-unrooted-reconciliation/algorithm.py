#!/usr/bin/env python3
"""Both-unrooted deep-coalescence score for binary, single-copy input trees.

The core implementation is exercised by checks/verify.py.  Its complete Python
execution is not Lean-verified; see the formalization boundary in README.md.
"""
from dataclasses import dataclass
from functools import cache
import argparse
import json
import sys

class Metric:
    """Euler-tour RMQ: O(n log n) preprocessing, O(1) distance queries."""
    def __init__(self, adj, labels):
        root = next(u for u in adj if u not in labels)
        self.depth = {}
        self.first = {}
        self.euler = []
        self.leaves = []
        self.leaf_vertex = {label: u for u, label in labels.items()}

        def visit(u, p, depth):
            self.depth[u] = depth
            self.first[u] = len(self.euler)
            self.euler.append(u)
            if u in labels:
                self.leaves.append(labels[u])
            for v in sorted(adj[u]):
                if v != p:
                    visit(v, u, depth + 1)
                    self.euler.append(u)
        visit(root, None, 0)
        self.table = [self.euler]
        k = 1
        while 1 << k <= len(self.euler):
            prev = self.table[-1]
            jump = 1 << (k-1)
            self.table.append([min(prev[i], prev[i+jump], key=self.depth.get)
                               for i in range(len(self.euler) - (1 << k) + 1)])
            k += 1

    def distance(self, a, b):
        u, v = self.leaf_vertex[a], self.leaf_vertex[b]
        i, j = sorted((self.first[u], self.first[v]))
        k = (j-i+1).bit_length()-1
        w = min(self.table[k][i], self.table[k][j-(1 << k)+1], key=self.depth.get)
        return self.depth[u] + self.depth[v] - 2*self.depth[w]


# Aggregates are (first leaf, last leaf, open-tour length, number of leaves).
EMPTY = (None, None, 0, 0)


@dataclass
class Segment:
    left: object
    right: object
    selected: tuple
    complement: tuple


class HullMerger:
    """Destructive sparse-segment merges for every S-side and its complement."""
    def __init__(self, metric):
        self.metric = metric
        self.order = metric.leaves
        self.position = {x: i for i, x in enumerate(self.order)}
        self.prefix = [0]
        for a, b in zip(self.order, self.order[1:]):
            self.prefix.append(self.prefix[-1] + metric.distance(a, b))
        self.allocations = 0
        self.overlaps = 0
        self.calls = 0

    def combine(self, a, b):
        if not a[3]:
            return b
        if not b[3]:
            return a
        return (a[0], b[1], a[2] + self.metric.distance(a[1], b[0]) + b[2], a[3]+b[3])

    def full(self, lo, hi):
        return (self.order[lo], self.order[hi-1], self.prefix[hi-1]-self.prefix[lo], hi-lo)

    def aggregates(self, t, lo, hi):
        return (EMPTY, self.full(lo, hi)) if t is None else (t.selected, t.complement)

    def singleton(self, label, lo=0, hi=None):
        if hi is None:
            hi = len(self.order)
        p = self.position[label]
        if not lo <= p < hi:
            return None
        self.allocations += 1
        if hi-lo == 1:
            return Segment(None, None, (label, label, 0, 1), EMPTY)
        mid = (lo+hi)//2
        left = self.singleton(label, lo, mid)
        right = self.singleton(label, mid, hi)
        a, ac = self.aggregates(left, lo, mid)
        b, bc = self.aggregates(right, mid, hi)
        return Segment(left, right, self.combine(a, b), self.combine(ac, bc))

    def merge(self, a, b, lo=0, hi=None):
        if hi is None:
            hi = len(self.order)
        self.calls += 1
        if a is None:
            return b
        if b is None:
            return a
        assert hi-lo > 1, "species subtrees must be disjoint"
        self.overlaps += 1
        mid = (lo+hi)//2
        a.left = self.merge(a.left, b.left, lo, mid)
        a.right = self.merge(a.right, b.right, mid, hi)
        x, xc = self.aggregates(a.left, lo, mid)
        y, yc = self.aggregates(a.right, mid, hi)
        a.selected = self.combine(x, y)
        a.complement = self.combine(xc, yc)
        return a

    def length(self, a):
        if a[3] <= 1:
            return 0
        tour = a[2] + self.metric.distance(a[1], a[0])
        assert tour % 2 == 0
        return tour//2

    def all_sides(self, adj, labels):
        root = next(u for u in adj if u not in labels)
        result = {}

        def visit(u, p):
            t = self.singleton(labels[u]) if u in labels else None
            for v in adj[u]:
                if v != p:
                    t = self.merge(t, visit(v, u))
            if p is not None:
                result[p, u] = (self.length(t.selected), t.selected[3])
                result[u, p] = (self.length(t.complement), t.complement[3])
            return t
        visit(root, None)
        assert self.overlaps <= self.allocations
        assert self.calls <= 2*self.overlaps + len(adj)-1
        return result


def all_species_scores(gadj, glabels, sadj, slabels):
    metric = Metric(gadj, glabels)
    merger = HullMerger(metric)
    hulls = merger.all_sides(sadj, slabels)
    weights = {(p, u): hulls[u, p][0]-2*hulls[u, p][1]+2 for p, u in hulls}
    assert all(w >= 0 for w in weights.values())
    e = next((u, v) for u in sadj for v in sadj[u] if u < v)

    def branch(p, u):
        return weights[p, u]+sum(branch(u, v) for v in sadj[u] if v != p)
    scores = {tuple(sorted(e)): branch(*e)+branch(*reversed(e))}

    def visit(p, u, score):
        for v in sadj[u]:
            if v != p:
                updated = score + weights[v, u]-weights[p, u]
                scores[tuple(sorted((u, v)))] = updated
                visit(u, v, updated)
    visit(*e, scores[tuple(sorted(e))])
    visit(*reversed(e), scores[tuple(sorted(e))])
    return scores, merger


def graph(tree):
    """Suppress the degree-two input root, retaining each original edge."""
    adj, labels = {}, {}

    def build(t):
        u = len(adj)
        adj[u] = set()
        if isinstance(t, str):
            labels[u] = t
        else:
            if not isinstance(t, (list, tuple)) or len(t) != 2:
                raise ValueError("Each internal node must have exactly two children")
            for child in t:
                v = build(child)
                adj[u].add(v)
                adj[v].add(u)
        return u
    root = build(tree)
    if len(labels) < 3 or len(set(labels.values())) != len(labels):
        raise ValueError("At least three distinct, single-copy taxon labels are required")
    a, b = adj.pop(root)
    adj[a].remove(root)
    adj[b].remove(root)
    adj[a].add(b)
    adj[b].add(a)
    return adj, labels


def render_rooting(adj, labels, edge):
    def visit(u, p):
        if u in labels:
            return labels[u]
        return [visit(v, u) for v in sorted(adj[u]) if v != p]
    a, b = edge
    return [visit(a, b), visit(b, a)]


def root_gene_for_split(adj, labels, marked_labels):
    """Linear scan for the formally proved simultaneous two-colour optimum."""
    @cache
    def counts(p, u):
        if u in labels:
            return (int(labels[u] in marked_labels), 1)
        parts = [counts(u, v) for v in adj[u] if v != p]
        return (sum(a for a, _ in parts), sum(n for _, n in parts))

    def hits(p, u, colour):
        a, n = counts(p, u)
        return a > 0 if colour else n > a

    def top(p, u, colour):
        if u in labels:
            return hits(p, u, colour)
        return all(hits(u, v, colour) for v in adj[u] if v != p)

    def good(u, v, colour):
        return ((hits(u, v, colour) and hits(v, u, colour)) or
                top(u, v, colour) or top(v, u, colour))

    for u in adj:
        for v in sorted(adj[u]):
            if u < v and good(u, v, True) and good(u, v, False):
                return (u, v)
    raise AssertionError("The two-colour root-existence invariant failed")


def reconcile(gene, species):
    """Return a jointly optimal pair of roots and every species-root score."""
    gadj, glabels = graph(gene)
    sadj, slabels = graph(species)
    if set(glabels.values()) != set(slabels.values()):
        raise ValueError("Gene and species trees must have the same taxon labels")
    sys.setrecursionlimit(max(sys.getrecursionlimit(), 8*len(gadj)+100))
    scores, merger = all_species_scores(gadj, glabels, sadj, slabels)
    sedge = min(scores, key=lambda e: (scores[e], e))
    marked = set()

    def collect(u, p):
        if u in slabels:
            marked.add(slabels[u])
        for v in sadj[u]:
            if v != p:
                collect(v, u)
    collect(*sedge)
    gedge = root_gene_for_split(gadj, glabels, marked)
    return {
        "extra_lineages": scores[sedge],
        "gene_root_edge": list(gedge),
        "species_root_edge": list(sedge),
        "gene_rooted": render_rooting(gadj, glabels, gedge),
        "species_rooted": render_rooting(sadj, slabels, sedge),
        "all_species_root_scores": [{"edge": list(e), "score": s} for e, s in sorted(scores.items())],
        "operation_counts": {"segment_nodes_allocated": merger.allocations,
                             "overlapping_merge_calls": merger.overlaps,
                             "total_merge_calls": merger.calls},
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", help="JSON file with binary nested-list gene and species trees")
    args = parser.parse_args()
    with open(args.input, encoding="utf-8") as handle:
        data = json.load(handle)
    print(json.dumps(reconcile(data["gene"], data["species"]), indent=2))

