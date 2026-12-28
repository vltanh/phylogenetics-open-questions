#!/usr/bin/env python3
"""Independent finite split graph oracle and exact proof-data generator.

Two universe constructions: recursive rooted bipartitions and pendant insertion.
Two graph constructions: common codimension-one faces and explicit NNI moves.
"""
from __future__ import annotations
from functools import lru_cache
from collections import defaultdict, Counter, deque
from pathlib import Path
import itertools, json, sys
BASE = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(BASE / 'src'))
import neighborhoods as nd

@lru_cache(None)
def rooted_bipartitions(mask):
    if mask & (mask - 1) == 0:
        return (frozenset(),)
    first = mask & -mask
    output = []
    a = (mask - 1) & mask
    while a:
        if a & first and a != mask:
            b = mask ^ a
            for ta in rooted_bipartitions(a):
                for tb in rooted_bipartitions(b):
                    output.append(ta | tb |
                                  ({a} if a & (a - 1) else set()) |
                                  ({b} if b & (b - 1) else set()))
        a = (a - 1) & mask
    return tuple(output)

def all_trees(n):
    return tuple(tuple(sorted(t)) for t in rooted_bipartitions((1 << n) - 2))

def insert_leaf(t, n, p):
    bit = 1 << n
    if p == (1 << n) - 2:
        return tuple(sorted(t + (p,)))
    q = p + bit if p & (p - 1) == 0 else p
    return tuple(sorted(tuple(s + bit if s & p == p else s for s in t) + (q,)))

@lru_cache(None)
def insertion_trees(n):
    if n == 3:
        return ((),)
    old = n - 1
    return tuple(insert_leaf(t, old, p) for t in insertion_trees(old)
                 for p in ((1 << old) - 2,) + tuple(1 << i for i in range(1, old)) + t)

def graph_faces(trees):
    bins = defaultdict(list)
    for i, t in enumerate(trees):
        for s in t:
            bins[tuple(a for a in t if a != s)].append(i)
    adj = [set() for _ in trees]
    for indices in bins.values():
        assert len(indices) == 3
        for i in indices:
            adj[i].update(set(indices) - {i})
    return adj

def explicit_nni(t, n):
    out = []
    for c in t:
        p = min([q for q in t if q != c and q & c == c] + [(1 << n) - 2])
        bit = c & -c
        a = max([q for q in t if q != c and q & c == q and q & bit] + [bit])
        b = c - a
        d = p - c
        rest = tuple(q for q in t if q != c)
        out.append(tuple(sorted(rest + (a + d,))))
        out.append(tuple(sorted(rest + (b + d,))))
    return out

def skeleton(t, n):
    masks = list(t) + [(1 << n) - 2]
    adj = {s: [] for s in masks}
    for s in t:
        p = min(m for m in masks if s != m and s & m == s)
        adj[s].append(p)
        adj[p].append(s)
    return adj

def full_adjacency(t, n):
    adj = {str(s): [str(x) for x in ns] for s, ns in skeleton(t, n).items()}
    full = (1 << n) - 2
    for i in range(n):
        p = full if i == 0 else min(s for s in list(t) + [full] if s & (1 << i))
        leaf = 'taxon_' + str(i)
        adj[leaf] = [str(p)]
        adj[str(p)].append(leaf)
    return adj

def distances(adj, origin):
    labels = {origin: 0}
    queue = deque([origin])
    while queue:
        v = queue.popleft()
        for w in adj[v]:
            if w not in labels:
                labels[w] = labels[v] + 1
                queue.append(w)
    return [labels[v] for v in range(len(adj))]

def shape_histogram(t, n):
    adj = skeleton(t, n)
    degrees = Counter(map(len, adj.values()))
    if n <= 5:
        return n - 3
    if n == 6:
        return 3 if degrees[3] == 0 else 4
    if n == 7:
        return 5 if degrees[3] == 0 else 6
    if degrees[3] == 0:
        return 7
    if degrees[3] == 2:
        return 10
    center = next(v for v, ns in adj.items() if len(ns) == 3)
    leaf_neighbors = sum(len(adj[w]) == 1 for w in adj[center])
    return 8 if leaf_neighbors == 2 else 9

def get_data():
    all_data = {}
    for n in range(3, 9):
        trees = insertion_trees(n)
        assert len(trees) == len(set(trees)) == nd.binary_count(n)
        assert set(trees) == set(all_trees(n))
        indexed = {t: i for i, t in enumerate(trees)}
        adj = graph_faces(trees)
        explicit = [[indexed[u] for u in explicit_nni(t, n)] for t in trees]
        assert all(set(row) == adj[i] and len(row) == 2 * (n - 3)
                   for i, row in enumerate(explicit))
        groups = defaultdict(list)
        for i, t in enumerate(trees):
            groups[nd.canonical_shape(skeleton(t, n))].append(i)
        cases = []
        for shape, members in sorted(groups.items()):
            src = members[0]
            labels = distances(adj, src)
            full_change = Counter(labels[j] for j, t in enumerate(trees) if not set(t) & set(trees[src]))
            assert tuple(full_change[r] for r in range(6)) == nd.LOCAL[shape]
            assert len(members) == nd.MULTIPLICITY[shape]
            assert nd.source_spheres(full_adjacency(trees[src], n)) == tuple(Counter(labels)[r] for r in range(6))
            ids = {shape_histogram(trees[j], n) for j in members}
            assert len(ids) == 1
            shape_id = ids.pop()
            assert list(nd.LOCAL)[shape_id] == shape
            cases.append({'shape': shape, 'shape_id': shape_id, 'source': src,
                          'multiplicity': len(members), 'labels': labels,
                          'full_change': [full_change[r] for r in range(6)],
                          'spheres': [Counter(labels)[r] for r in range(6)],
                          'diameter_from_source': max(labels)})
        pair_counts = [sum(c['multiplicity'] * c['spheres'][r] for c in cases) for r in range(6)]
        assert tuple(pair_counts) == nd.ordered_pair_spheres(n)
        all_data[n] = {'trees': trees, 'neighbors': explicit, 'cases': cases,
                       'ordered_pair_spheres': pair_counts}
    return all_data

if __name__ == '__main__':
    data = get_data()
    summary = {n: {'vertices': len(d['trees']), 'directed_edges': sum(map(len, d['neighbors'])),
                   'cases': [{k: v for k, v in c.items() if k != 'labels'} for c in d['cases']],
                   'ordered_pair_spheres': d['ordered_pair_spheres']} for n, d in data.items()}
    (BASE / 'checks' / 'core-summary.json').write_text(json.dumps(summary, indent=2) + '\n')
    print(json.dumps({'core_vertices': sum(len(d['trees']) for d in data.values()),
                      'directed_edges': sum(sum(map(len, d['neighbors'])) for d in data.values()),
                      'source_shapes': sum(len(d['cases']) for d in data.values()),
                      'universe_and_graph_agreement': True,
                      'local_tables_source_dp_and_ordered_pairs': True}, indent=2))
