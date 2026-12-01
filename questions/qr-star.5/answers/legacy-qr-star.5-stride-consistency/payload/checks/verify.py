#!/usr/bin/env python3
"""Independent exact checks for the STRIDE lossless certificate theorem.

No external dependencies.  --upstream PATH additionally compares literal
outputs with an unmodified STRIDE checkout at the commit recorded in README.
The small ETE-compatible adapter is original code, not a STRIDE source copy.
"""
from __future__ import annotations
import argparse
import importlib.util
import itertools
import json
import math
from collections import Counter, defaultdict
from functools import lru_cache
from pathlib import Path
import sys
import types


def leaves(t):
    return frozenset([t]) if isinstance(t, int) else leaves(t[0]) | leaves(t[1])


def clusters(t):
    if isinstance(t, int):
        return {leaves(t)}
    return {leaves(t)} | clusters(t[0]) | clusters(t[1])


def internals(t):
    return 0 if isinstance(t, int) else 1 + internals(t[0]) + internals(t[1])


@lru_cache(None)
def shapes(n):
    if n == 1:
        return (None,)
    out = []
    for i in range(1, n // 2 + 1):
        for a in shapes(i):
            for b in shapes(n - i):
                if i == n-i and repr(a) > repr(b):
                    continue
                out.append((a, b))
    return tuple(out)


def label(shape, start=0):
    if shape is None:
        return start, start + 1
    a, j = label(shape[0], start)
    b, j = label(shape[1], j)
    return (a, b), j


@lru_cache(None)
def histories(s, d):
    """Every ordered lossless duplication/speciation history with d births."""
    out = set()
    if d == 0:
        out.add(s)
    if not isinstance(s, int):
        for j in range(d + 1):
            for a in histories(s[0], j):
                for b in histories(s[1], d-j):
                    out.add((a, b))
    if d:
        for j in range(d):
            for a in histories(s, j):
                for b in histories(s, d-1-j):
                    out.add((a, b))
    return frozenset(out)


class Graph:
    def __init__(self, t):
        self.adj = defaultdict(set)
        self.species = {}
        self.next = 0
        def visit(u):
            v = self.next
            self.next += 1
            if isinstance(u, int):
                self.species[v] = u
            else:
                for ch in u:
                    w = visit(ch)
                    self.adj[v].add(w)
                    self.adj[w].add(v)
            return v
        r = visit(t)
        if len(self.adj[r]) == 2:
            a, b = self.adj[r]
            self.adj[a].remove(r)
            self.adj[b].remove(r)
            self.adj[a].add(b)
            self.adj[b].add(a)
            del self.adj[r]
        self.vertices = set(self.adj) | set(self.species)

    @lru_cache(None)
    def side(self, u, v):
        if v in self.species:
            return frozenset([self.species[v]])
        return frozenset().union(*(self.side(v, w) for w in self.adj[v] if w != u))

    def levels(self, u, v):
        if v in self.species:
            return [[self.side(u, v)]]
        return [([self.side(v, w)] if w in self.species else
                 [self.side(w, z) for z in sorted(self.adj[w]) if z != v])
                for w in sorted(self.adj[v]) if w != u]

    def blocks(self):
        return {self.side(u, v): self.levels(u, v)
                for u in self.vertices for v in self.adj[u]
                if len(self.side(u, v)) >= 2}


def fits(actual, expected):
    """Local split test; equivalent to STRIDE LocalCheck_clades on binary trees."""
    obs = [frozenset().union(*row) for row in actual]
    exp = [frozenset().union(*row) for row in expected]
    return len(obs) == len(exp) == 2 and any(
        obs[0] <= exp[i] and obs[1] <= exp[1-i] for i in [0, 1])


def detect(species_tree, gene_tree):
    s, g = Graph(species_tree), Graph(gene_tree)
    universe = leaves(species_tree)
    if len(leaves(gene_tree)) < 3:
        return Counter()
    blocks = s.blocks()
    out = Counter()
    for v in g.vertices:
        if len(g.adj[v]) != 3:
            continue
        for a, b in itertools.combinations(sorted(g.adj[v]), 2):
            A, B = g.side(v, a), g.side(v, b)
            if len(A) == 1 and A == B:
                out[A] += 1
            if min(len(A), len(B)) < 2:
                continue
            choices_a = [C for C in blocks if A <= C]
            choices_b = [C for C in blocks if B <= C]
            if not choices_a or not choices_b:
                continue
            ma, mb = min(map(len, choices_a)), min(map(len, choices_b))
            for C in choices_a:
                if len(C) != ma or len(C) != mb or C not in choices_b:
                    continue
                expected = blocks[C]
                if not all(A & D and B & D for row in expected for D in row):
                    continue
                if fits(g.levels(v, a), expected) and fits(g.levels(v, b), expected):
                    out[C] += 1
    return out


def score(universe, root_side, counts):
    return sum(m for C, m in counts.items() if not C <= root_side and not C <= universe-root_side)


def mp_roots(s, counts):
    U = leaves(s)
    candidates = {min((C, U-C), key=lambda x: (len(x), sorted(x)))
                  for C in clusters(s) if C != U}
    scores = {C: score(U, C, counts) for C in candidates}
    best = min(scores.values())
    return {C for C in candidates if scores[C] == best}


class Adapter:
    """Only public ETE operations used by the upstream duplication detector."""
    def __init__(self, g, v, parent=None):
        self.name = f'{g.species[v]}_{v}' if v in g.species else f'v{v}'
        self.up = parent
        self.vertex = v
        self.children = [Adapter(g, w, self) for w in sorted(g.adj[v])
                         if parent is None or w != parent.vertex]

    def get_children(self): return self.children
    def is_leaf(self): return not self.children
    def is_root(self): return self.up is None
    def get_tree_root(self): return self if self.is_root() else self.up.get_tree_root()
    def get_ancestors(self): return [] if self.is_root() else [self.up] + self.up.get_ancestors()
    def get_leaf_names(self):
        return [self.name] if self.is_leaf() else sum((c.get_leaf_names() for c in self.children), [])
    def __len__(self): return len(self.get_leaf_names())
    def add_feature(self, key, value): setattr(self, key, value)
    def traverse(self, order='preorder'):
        if order == 'preorder': yield self
        for c in self.children: yield from c.traverse(order)
        if order == 'postorder': yield self


def load_upstream(path):
    sys.modules.setdefault('probroot', types.ModuleType('probroot'))
    spec = importlib.util.spec_from_file_location('upstream_stride', Path(path)/'stride/stride.py')
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def upstream_detect(module, s, g):
    graph = Graph(g)
    v = next(v for v in graph.vertices if len(graph.adj[v]) == 3)
    tree = Adapter(graph, v)
    conv = lambda name: int(name.split('_')[0])
    U = leaves(s)
    blocks = {B:[[set(C) for C in row] for row in levels]
              for B,levels in Graph(s).blocks().items()}
    counts, _ = module.SupportedHierachies(tree, set(tree.get_leaf_names()), leaves(g), conv,
                                          U, blocks, {}, 'in-memory', False)
    return Counter(counts)


def constants(n, height, length, maximum_birth, root_birth_exposure, loss_bound):
    q = n*n*(2*math.exp(2*maximum_birth*height)-math.exp(maximum_birth*height))
    c = 12*n
    p = root_birth_exposure*math.exp(-2*(maximum_birth+loss_bound)*length)
    gap = p-c*loss_bound*height*q
    radius = min(maximum_birth,
                 root_birth_exposure*math.exp(-4*maximum_birth*length)/(2*c*height*q))
    return {'second_moment_bound':q, 'count_constant':c, 'witness_lower_bound':p,
            'score_gap_lower_bound':gap, 'explicit_loss_radius':radius}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--upstream', type=Path)
    args = ap.parse_args()
    upstream = load_upstream(args.upstream) if args.upstream else None
    count_histories = count_witnesses = count_supports = count_upstream = 0
    for n in range(3, 8):
        for shape in shapes(n):
            s, _ = label(shape)
            U = leaves(s)
            for d in range(3):
                for g in histories(s, d):
                    found = detect(s, g)
                    assert all(C in clusters(s) and C != U for C in found)
                    assert score(U, leaves(s[0]), found) == 0
                    if upstream and count_upstream < 350:
                        assert found == upstream_detect(upstream, s, g), (s, g, found)
                        count_upstream += 1
                    count_histories += 1
            # The root certificate criterion is necessary and sufficient,
            # independently of which lossless histories generated the counts.
            proper = sorted(clusters(s)-{U}, key=lambda C: (len(C), sorted(C)))
            for mask in range(1 << len(proper)):
                cnt = Counter({C:1 for i,C in enumerate(proper) if mask >> i & 1})
                wanted = all(len(leaves(a)) == 1 or cnt[leaves(a)] > 0 for a in s)
                assert (len(mp_roots(s, cnt)) == 1) == wanted
                count_supports += 1
            witnesses = []
            for i in [0, 1]:
                a, b = s[i], s[1-i]
                if len(leaves(a)) > 1:
                    g = ((a, a), b)
                    found = detect(s, g)
                    assert found[leaves(a)] == 1
                    assert sum(found.values()) == 1
                    if upstream:
                        assert found == upstream_detect(upstream, s, g)
                        count_upstream += 1
                    witnesses.append(found)
                    count_witnesses += 1
            total = sum(witnesses, Counter())
            assert len(mp_roots(s, total)) == 1
    # Nonvacuous positive-loss example (rates and times in the same units).
    example0 = constants(4, 1, 5, 0.1, 0.05, 0)
    rho = example0['explicit_loss_radius'] / 2
    example = constants(4, 1, 5, 0.1, 0.05, rho)
    assert example['score_gap_lower_bound'] > 0
    result = {'lossless_histories':count_histories, 'isolated_root_witnesses':count_witnesses,
              'all_support_subsets':count_supports, 'upstream_output_comparisons':count_upstream,
              'positive_loss_example': {'maximum_loss_rate':rho, **example}}
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
