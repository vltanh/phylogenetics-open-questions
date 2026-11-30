#!/usr/bin/env python3
"""Exact edge-root posteriors for Aldous beta splitting, beta > -2.

Input JSON: {"edges": [["a", "x"], ...]}.
The graph must be an unrooted binary tree (degrees one and three).
Labels identify vertices. Arithmetic is exact for a rational beta.

Examples:
  python root_posterior.py example.json --beta=-1 --coverage=19/20
  python root_posterior.py --demo --beta=-7/4

Posterior evaluation uses O(n) arithmetic operations and O(n) storage.
Optional minimum-cardinality coverage sets use sorting, O(n log n).
Bit complexity is additional; rational numerators can grow with n.
"""
from __future__ import annotations
import argparse
from collections import defaultdict
from fractions import Fraction as Q
import json


def _key(a, b):
    return tuple(sorted((a, b)))


def validate(edges):
    edges = [tuple(map(str, e)) for e in edges]
    if not edges or any(len(e) != 2 or e[0] == e[1] for e in edges):
        raise ValueError('Need nonempty nonloop edges.')
    if len({_key(*e) for e in edges}) != len(edges):
        raise ValueError('Repeated edges are not allowed.')
    graph = defaultdict(list)
    for a, b in edges:
        graph[a].append(b); graph[b].append(a)
    if any(len(ns) not in (1, 3) for ns in graph.values()):
        raise ValueError('Every vertex must have degree one or three.')
    if len(edges) != len(graph) - 1:
        raise ValueError('Input must be a tree.')
    start = min(graph)
    parent, order = {start: None}, [start]
    for v in order:
        for u in graph[v]:
            if u == parent[v]:
                continue
            if u in parent:
                raise ValueError('Input contains a cycle.')
            parent[u] = v; order.append(u)
    if len(order) != len(graph):
        raise ValueError('Input is disconnected.')
    below = {}
    for v in reversed(order):
        below[v] = int(len(graph[v]) == 1) + sum(
            below[u] for u in graph[v] if parent.get(u) == v)
    n = below[start]
    side = {}
    for v in order[1:]:
        p = parent[v]
        side[p, v], side[v, p] = below[v], n - below[v]
    return graph, side, n


def psi_values(beta, n):
    b = Q(beta) + 2
    if b <= 0:
        raise ValueError('This evaluator requires beta > -2; the comb endpoint is excluded.')
    psi = [Q(1)] * (n + 1)
    if n >= 2:
        psi[2] = b
    for k in range(2, n):
        x = psi[k]
        psi[k + 1] = (b + k - 1) * x / (2*b + k - 2 + x)
    return psi


def root_posterior(edges, beta=Q(-1), coverage=None):
    graph, side, n = validate(edges)
    psi = psi_values(beta, n)
    first = _key(*map(str, edges[0]))
    scores = {first: Q(1)}
    stack = [(first[0], first[1]), (first[1], first[0])]
    updates = 0
    while stack:
        parent, node = stack.pop()
        current = scores[_key(parent, node)]
        if len(graph[node]) == 1:
            continue
        children = [v for v in graph[node] if v != parent]
        for child in children:
            # Root moves from parent--node to node--child.
            scores[_key(node, child)] = (
                current * psi[n - side[node, child]] / psi[side[parent, node]])
            updates += 1
            stack.append((node, child))
    total = sum(scores.values(), Q(0))
    probabilities = {e: x / total for e, x in scores.items()}
    best = max(probabilities.values())
    result = {
        'n': n, 'beta': str(Q(beta)), 'edge_count': len(scores),
        'relative_score_updates': updates,
        'posterior': probabilities,
        'map_edges': sorted(e for e,p in probabilities.items() if p == best),
        'optimal_conditional_exact_success': best,
    }
    if coverage is not None:
        coverage = Q(coverage)
        if not 0 < coverage <= 1:
            raise ValueError('Coverage must be in (0,1].')
        ordered = sorted(probabilities, key=lambda e: (-probabilities[e], e))
        selected, covered = [], Q(0)
        for e in ordered:
            selected.append(e); covered += probabilities[e]
            if covered >= coverage:
                break
        result['coverage_set'] = selected
        result['coverage_probability'] = covered
        result['requested_coverage'] = coverage
    return result


def json_result(result):
    out = dict(result)
    out['posterior'] = [
        {'edge': list(e), 'probability': str(p)}
        for e,p in sorted(result['posterior'].items())]
    for k,v in list(out.items()):
        if isinstance(v, Q): out[k] = str(v)
    return out


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('input', nargs='?')
    parser.add_argument('--beta', default='-1')
    parser.add_argument('--coverage')
    parser.add_argument('--demo', action='store_true')
    args = parser.parse_args()
    if args.demo:
        edges = [['a','x'], ['b','x'], ['x','y'], ['c','y'], ['y','z'], ['d','z'], ['e','z']]
    elif args.input:
        with open(args.input) as f: edges=json.load(f)['edges']
    else:
        parser.error('Provide input JSON or --demo.')
    print(json.dumps(json_result(root_posterior(edges, Q(args.beta), args.coverage)), indent=2))

if __name__ == '__main__': main()
