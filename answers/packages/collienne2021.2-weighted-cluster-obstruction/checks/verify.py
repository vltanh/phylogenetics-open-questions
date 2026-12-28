#!/usr/bin/env python3
"""Exact independent checks for the uniform weighted-cluster obstruction.

The family is specified by interval clades.  Legality is checked independently
by coalescent block mergers and by local rotations of the inferred binary tree.
Shortest paths use the entire ranked-tree graph, with integer-scaled weights.
This program does not invoke Lean and is not a substitute for kernel checking.
"""
from __future__ import annotations
import argparse
from fractions import Fraction
from heapq import heappop, heappush
from itertools import combinations
import json
from math import factorial
from pathlib import Path


def bits(items):
    return sum(1 << a for a in items)


def A(r):
    return bits(range(2, r + 3))


def F(r):
    return bits(range(r + 1))


C = 3


def P(k, j):
    return tuple(A(r) if r <= j else C if r == j + 1 else F(r)
                 for r in range(1, k + 3))


def Q(k, j):
    return tuple(A(r) if r < j else C if r == j else A(j) if r == j + 1 else F(r)
                 for r in range(1, k + 3))


def H(k, j):
    return tuple(A(r) if r <= j else (1 | bits(range(2, j + 3)))
                 if r == j + 1 else F(r) for r in range(1, k + 3))


def I(k, j):
    return tuple(A(r) if r < j else (1 | bits(range(2, j + 2))) if r == j
                 else (1 | bits(range(2, j + 3))) if r == j + 1 else F(r)
                 for r in range(1, k + 3))


def merge_children(t):
    """Infer the actual binary tree by successive mergers of extant blocks."""
    n = len(t) + 1
    blocks = {1 << i for i in range(n)}
    children = {}
    for c in t:
        picked = [b for b in blocks if b & c == b]
        assert len(picked) == 2 and picked[0] | picked[1] == c, (t, c, picked)
        assert picked[0] & picked[1] == 0
        blocks.difference_update(picked)
        assert c not in blocks and c not in children
        blocks.add(c)
        children[c] = tuple(picked)
    assert blocks == {(1 << n) - 1}
    return children


def neighbors(t, children=None):
    """Generate exactly the original adjacent rank swaps and two local NNIs."""
    children = merge_children(t) if children is None else children
    for i in range(len(t) - 1):
        a, b = t[i:i+2]
        if a & b == 0:
            yield t[:i] + (b, a) + t[i+2:], 'rank'
        else:
            assert a & b == a and a in children[b]
            outside = b ^ a
            for child in children[a]:
                yield t[:i] + (outside | child,) + t[i+1:], 'nni'


def literal_kind(t, u):
    """Check the clade-contraction predicate used by the Lean model."""
    diff = [r for r in range(len(t)) if t[r] != u[r]]
    if len(diff) == 1:
        i = diff[0]
        assert i + 1 < len(t)
        assert t[i] & t[i+1] == t[i]
        assert u[i] & t[i+1] == u[i]
        return 'nni'
    assert len(diff) == 2
    i, j = diff
    assert j == i + 1 and t[i] == u[j] and t[j] == u[i] and t[i] & t[j] == 0
    return 'rank'


def paths(k):
    protected = [P(k, k)]
    for j in range(k, 0, -1):
        protected.extend([Q(k, j), P(k, j-1)])
    shortcut = [P(k, k), H(k, k)]
    for j in range(k, 0, -1):
        shortcut.extend([I(k, j), H(k, j-1)])
    shortcut.append(P(k, 0))
    return protected, shortcut


def check_family(max_k):
    vertices = edges = 0
    for k in range(max_k + 1):
        protected, shortcut = paths(k)
        assert all(C in t for t in protected)
        assert protected[0] == shortcut[0] == P(k, k)
        assert protected[-1] == shortcut[-1] == P(k, 0)
        for p, expected in [(protected, {'rank': k, 'nni': k}),
                            (shortcut, {'rank': 0, 'nni': 2*k+2})]:
            counts = {'rank': 0, 'nni': 0}
            for t in p:
                merge_children(t)
                vertices += 1
            for t, u in zip(p, p[1:]):
                neigh = dict(neighbors(t))
                assert u in neigh, (k, t, u)
                kind = neigh[u]
                assert literal_kind(t, u) == kind
                counts[kind] += 1
                edges += 1
            assert counts == expected
        assert sum(not (c & 1) for c in P(k, k)) == k
        assert sum(not (c & 1) for c in P(k, 0)) == 0
        assert P(k, k).index(C) + 1 == k + 1
        assert P(k, 0).index(C) + 1 == 1
    return {'k_min': 0, 'k_max': max_k, 'path_vertices_checked': vertices,
            'literal_local_moves_checked': edges}


def all_trees(n):
    answer = []
    def rec(parts, history):
        if len(parts) == 1:
            answer.append(tuple(history))
            return
        for i, j in combinations(range(len(parts)), 2):
            c = parts[i] | parts[j]
            rest = [x for r, x in enumerate(parts) if r != i and r != j]
            rec(rest + [c], history + [c])
    rec([1 << i for i in range(n)], [])
    assert len(answer) == factorial(n) * factorial(n-1) // 2**(n-1)
    assert len(set(answer)) == len(answer)
    return answer


def shortest(adj, src, dst, rho, allowed=None):
    """Dijkstra using integers only; rho is an exact Fraction."""
    dist = [None] * len(adj)
    dist[src] = 0
    heap = [(0, src)]
    while heap:
        d, v = heappop(heap)
        if d != dist[v]:
            continue
        if v == dst:
            return Fraction(d, rho.denominator)
        for w, rank in adj[v]:
            if allowed is not None and not allowed[w]:
                continue
            dn = d + (rho.numerator if rank else rho.denominator)
            if dist[w] is None or dn < dist[w]:
                dist[w] = dn
                heappush(heap, (dn, w))
    raise AssertionError('Disconnected permitted subgraph')


def check_full_graphs(max_n):
    rows = []
    for n in range(4, max_n + 1):
        k = n - 3
        trees = all_trees(n)
        ix = {t: i for i, t in enumerate(trees)}
        adj = [[(ix[u], kind == 'rank') for u, kind in neighbors(t)] for t in trees]
        allowed = [C in t for t in trees]
        s, t = ix[P(k, k)], ix[P(k, 0)]
        weights = sorted({Fraction(0), Fraction(1, 2), Fraction(1),
                          Fraction(1) + Fraction(1, k),
                          Fraction(1) + Fraction(2, k),
                          Fraction(1) + Fraction(3, k), Fraction(2), Fraction(5)})
        for rho in weights:
            full = shortest(adj, s, t, rho)
            protected = shortest(adj, s, t, rho, allowed)
            assert protected == k * (rho + 1)
            assert full == min(2*k+2, protected)
            assert (full < protected) == (k * (rho - 1) > 2)
            if k * (rho - 1) > 2:
                assert full < protected
            rows.append({'n': n, 'states': len(trees), 'rho': str(rho),
                         'full_distance': str(full), 'preserving_distance': str(protected)})
    return rows


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--max-k', type=int, default=60)
    parser.add_argument('--max-n', type=int, default=7)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    out = {'status': 'PASS', 'arbitrary_size_family': check_family(args.max_k),
           'complete_graph_distance_checks': check_full_graphs(args.max_n),
           'arithmetic': 'Exact integer bitsets and rational edge weights',
           'scope': 'independent paths and finite graph distances'}
    payload = json.dumps(out, indent=2) + '\n'
    if args.output:
        args.output.write_text(payload)
    print(json.dumps({'status': out['status'], **out['arbitrary_size_family'],
                      'complete_graph_cases': len(out['complete_graph_distance_checks']),
                      'largest_complete_graph': max(row['states'] for row in out['complete_graph_distance_checks'])}, indent=2))


if __name__ == '__main__':
    main()
