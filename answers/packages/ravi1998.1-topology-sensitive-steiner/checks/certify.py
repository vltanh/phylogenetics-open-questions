#!/usr/bin/env python3
"""Compute exact topology certificates, using no sequence or median calculations.

Input JSON: {"p": 4, "edges": [["u","v"], ...]}.
Vertices must be strings; internal degree-two vertices should first be suppressed.
The certificate assumes exact candidate optimization and a metric.
"""
from fractions import Fraction as F
from pathlib import Path
import argparse
import json


def certify(data):
    p = data['p']
    if not isinstance(p, int) or isinstance(p, bool) or p < 2:
        raise ValueError('p must be an integer at least 2')
    adj = {}
    seen_edges = set()
    for pair in data['edges']:
        if not isinstance(pair, (list, tuple)) or len(pair) != 2 or not all(isinstance(v, str) for v in pair):
            raise ValueError('each edge must contain two vertex names')
        a, b = pair
        if a == b or tuple(sorted(pair)) in seen_edges:
            raise ValueError('loops and duplicate edges are not allowed')
        seen_edges.add(tuple(sorted(pair)))
        adj.setdefault(a, set()).add(b)
        adj.setdefault(b, set()).add(a)
    if len(adj) < 2 or len(seen_edges) != len(adj) - 1:
        raise ValueError('input must be a tree with at least two vertices')
    visited, todo = set(), [next(iter(adj))]
    while todo:
        v = todo.pop()
        if v not in visited:
            visited.add(v)
            todo.extend(adj[v] - visited)
    if len(visited) != len(adj):
        raise ValueError('input must be connected')
    if any(len(ns) == 2 for ns in adj.values()):
        raise ValueError('suppress internal degree-two vertices first')
    k = sum(len(ns) == 1 for ns in adj.values())
    baseline = F(2 * (k - 1), k)
    def visit(v, parent, coeff, initial=F(1)):
        stack = [(v, parent, initial)]
        while stack:
            v, parent, incoming = stack.pop()
            children = adj[v] - {parent}
            d = len(children)
            if not d:
                continue
            charge = min(1, d - 2) if d <= p else d - 2
            q = 1 + (charge + incoming) / d
            assert 1 <= q < 2
            for w in children:
                coeff[tuple(sorted((v, w)))] = q
                stack.append((w, v, q))

    def certificates():
        for a, b in sorted(seen_edges):
            coeff = {(a, b): F(1)}
            visit(a, b, coeff)
            visit(b, a, coeff)
            assert set(coeff) == seen_edges
            yield max(coeff.values()), ('edge', a, b), coeff
        for v in sorted(adj):
            d = len(adj[v])
            if d < 3:
                continue
            q = F(1) if d <= p else F(2 * (d - 1), d)
            coeff = {}
            for w in adj[v]:
                coeff[tuple(sorted((v, w)))] = q
                visit(w, v, coeff, q)
            assert set(coeff) == seen_edges
            yield max(coeff.values()), ('vertex', v), coeff

    R, root, coeff = min(certificates(), key=lambda x: (x[0], x[1]))
    return {
        'status': 'certified_shape', 'budget': p,
        'topology_bound': str(R), 'topology_bound_decimal': float(R),
        'known_leaf_labeling_bound': str(baseline), 'combined_bound': str(min(baseline, R)),
        'selected_root': list(root), 'root_positions_examined': len(seen_edges) + len(adj) - k,
        'edge_coefficients': [dict(edge=list(e), coefficient=str(coeff[e])) for e in sorted(coeff)],
        'scope': 'Exact medians of every input-leaf subset of size at most p, followed by exact candidate labeling with metric costs.',
        'baseline_source': 'Wang, Jiang and Lawler (1996), Lemma 1: 2(1-1/k), doi:10.1007/BF01955679.'
    }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('input', type=Path)
    ap.add_argument('--output', type=Path)
    args = ap.parse_args()
    result = certify(json.loads(args.input.read_text()))
    text = json.dumps(result, indent=2) + '\n'
    if args.output:
        args.output.write_text(text)
    print(text, end='')

if __name__ == '__main__':
    main()
