#!/usr/bin/env python3
"""Exact NNI spheres through radius five, for every finite binary phylogenetic tree.

Input for source counts is an unrooted tree adjacency map with vertices of degree
one or three. Leaf names do not affect the answer. All arithmetic uses integers.
No enumeration of the ambient labelled tree space occurs in the production DP.
"""
from __future__ import annotations
import argparse
from collections import defaultdict
from functools import lru_cache
from fractions import Fraction
from itertools import product
from math import factorial
import json
from pathlib import Path

RADIUS = 5
ZERO = (0,) * (RADIUS + 1)
ONE = (1,) + (0,) * RADIUS
# Canonical unrooted internal skeleton; local full-change sphere counts 0..5.
# Parenthesis strings are the minimum rooted encoding over all internal roots.
LOCAL = {
    '()': (1, 0, 0, 0, 0, 0),
    '(())': (0, 2, 0, 0, 0, 0),
    '((()))': (0, 0, 8, 2, 0, 0),
    '(((())))': (0, 0, 0, 36, 34, 4),
    '((()()))': (0, 0, 0, 24, 44, 0),
    '((((()))))': (0, 0, 0, 0, 168, 320),
    '(((()())))': (0, 0, 0, 0, 112, 304),
    '(((((())))))': (0, 0, 0, 0, 0, 796),
    '((((()()))))': (0, 0, 0, 0, 0, 528),
    '((((())())))': (0, 0, 0, 0, 0, 528),
    '(((()())()))': (0, 0, 0, 0, 0, 384),
}
# Number of labelled d-port binary source trees of each shape.
MULTIPLICITY = {
    '()': 1, '(())': 3, '((()))': 15,
    '(((())))': 90, '((()()))': 15,
    '((((()))))': 630, '(((()())))': 315,
    '(((((())))))': 5040, '((((()()))))': 2520,
    '((((())())))': 2520, '(((()())()))': 315,
}

def add(a, b):
    return tuple(x + y for x, y in zip(a, b))

def mul(a, b):
    out = [0] * (RADIUS + 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b[:RADIUS + 1 - i]):
            out[i + j] += x * y
    return tuple(out)

def power(a, k):
    out = ONE
    while k:
        if k & 1:
            out = mul(out, a)
        a = mul(a, a)
        k //= 2
    return out

def canonical_shape(adj):
    """Only called on at most six vertices, never on the large input tree."""
    def rooted(v, p):
        return '(' + ''.join(sorted(rooted(w, v) for w in adj[v] if w != p)) + ')'
    return min(rooted(v, None) for v in adj)

@lru_cache(None)
def open_size(shape):
    return 1 + sum(open_size(child) for child in shape)

@lru_cache(None)
def close_weight(shape):
    adj = defaultdict(list)
    def visit(t, p=None):
        v = len(adj)
        adj[v] = []
        if p is not None:
            adj[v].append(p)
            adj[p].append(v)
        for child in t:
            visit(child, v)
    visit(shape)
    return LOCAL[canonical_shape(adj)]

def validate_tree(adjacency):
    adj = {str(v): [str(w) for w in ws] for v, ws in adjacency.items()}
    if len(adj) != len(adjacency):
        raise ValueError('Vertex names must remain distinct when converted to strings.')
    if len(adj) < 4:
        raise ValueError('At least three leaves are required.')
    for v, ws in adj.items():
        if len(ws) not in (1, 3) or len(set(ws)) != len(ws) or v in ws:
            raise ValueError('Vertices must have degree one or three; loops/multiedges are forbidden.')
        if any(w not in adj or v not in adj[w] for w in ws):
            raise ValueError('Adjacency must be symmetric with all vertices present.')
    seen = set()
    todo = [next(iter(adj))]
    while todo:
        v = todo.pop()
        if v in seen:
            continue
        seen.add(v)
        todo.extend(adj[v])
    if len(seen) != len(adj) or sum(map(len, adj.values())) != 2 * (len(adj) - 1):
        raise ValueError('Input must be a connected tree.')
    return adj

def source_spheres(adjacency):
    """Return numbers of distinct trees at NNI distances 0,1,...,5 in O(n) arithmetic."""
    adj = validate_tree(adjacency)
    inner = {v: [w for w in ws if len(adj[w]) == 3]
             for v, ws in adj.items() if len(ws) == 3}
    root = min(inner)
    parent = {root: None}
    order = [root]
    for v in order:
        for w in inner[v]:
            if w != parent[v]:
                parent[w] = v
                order.append(w)
    states = {}
    for v in reversed(order):
        cur = {(): ONE}
        for child in inner[v]:
            if child == parent[v]:
                continue
            nxt = defaultdict(lambda: ZERO)
            for open_left, count_left in cur.items():
                for open_right, count_right in states[child].items():
                    counts = mul(count_left, count_right)
                    # Cut the source edge: finish the child's selected component.
                    nxt[open_left] = add(nxt[open_left], mul(counts, close_weight(open_right)))
                    # Select it: merge the open components across that edge.
                    if open_size(open_left) + open_size(open_right) <= RADIUS + 1:
                        merged = tuple(sorted(open_left + (open_right,)))
                        nxt[merged] = add(nxt[merged], counts)
            cur = {s: p for s, p in nxt.items() if any(p)}
            del states[child]
        states[v] = cur
    answer = ZERO
    for open_component, counts in states[root].items():
        answer = add(answer, mul(counts, close_weight(open_component)))
    return answer

def port_weights():
    out = {d: ZERO for d in range(3, 9)}
    for shape, local in LOCAL.items():
        d = shape.count('(') + 2
        out[d] = add(out[d], tuple(MULTIPLICITY[shape] * c for c in local))
    return out

@lru_cache(None)
def binary_count(n):
    if n < 3:
        raise ValueError('At least three leaves are required.')
    out = 1
    for k in range(3, 2 * n - 4, 2):
        out *= k
    return out

def profiles():
    """There are exactly 19 possible nonbinary degree profiles through excess five."""
    for counts in product(*(range(RADIUS // excess + 1) for excess in range(1, 6))):
        if sum((i + 1) * k for i, k in enumerate(counts)) <= RADIUS:
            yield counts

PROFILES = tuple(profiles())

def ordered_pair_spheres(n):
    """Exact counts of ordered pairs of uniform labelled n-leaf trees, distances 0..5.

    A constant 19 profiles are visited. Factorial computation is O(n) integer
    multiplications; coefficient arithmetic after precomputation is O(1) in n.
    """
    if n < 3:
        raise ValueError('At least three leaves are required.')
    weights = port_weights()
    answer = ZERO
    for counts in PROFILES:
        k3 = n - 2 - sum((d - 2) * k for d, k in zip(range(4, 9), counts))
        if k3 < 0:
            continue
        all_counts = (k3,) + counts
        K = sum(all_counts)
        numerator = factorial(n + K - 2)
        denominator = 1
        decoration = ONE
        for d, k in zip(range(3, 9), all_counts):
            denominator *= factorial(k) * factorial(d - 1) ** k
            if d > 3:
                decoration = mul(decoration, power(weights[d], k))
        scaffold_count, rem = divmod(numerator, denominator)
        if rem:
            raise ArithmeticError('Nonintegral Cayley degree-profile count.')
        answer = add(answer, tuple(scaffold_count * c for c in decoration))
    return answer

def chance(n, radius=5):
    if not 0 <= radius <= RADIUS:
        raise ValueError('The proved radius range is 0 through 5.')
    return Fraction(sum(ordered_pair_spheres(n)[:radius + 1]), binary_count(n) ** 2)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--tree', type=Path, help='JSON undirected adjacency map for a binary phylogenetic tree')
    parser.add_argument('--taxa', type=int, help='Unconditional probability for two independent uniform labelled trees')
    parser.add_argument('--radius', type=int, default=5)
    args = parser.parse_args()
    if not 0 <= args.radius <= RADIUS:
        parser.error('The proved radius range is 0 through 5.')
    if args.tree:
        adj = json.loads(args.tree.read_text())
        spheres = source_spheres(adj)
        n = sum(len(ws) == 1 for ws in adj.values())
        p = Fraction(sum(spheres[:args.radius + 1]), binary_count(n))
        print(json.dumps({'taxa': n, 'spheres_0_to_5': spheres, 'ball_radius': args.radius,
                          'conditional_probability': str(p)}, indent=2))
    elif args.taxa is not None:
        p = chance(args.taxa, args.radius)
        print(json.dumps({'taxa': args.taxa, 'ordered_pair_spheres_0_to_5': ordered_pair_spheres(args.taxa),
                          'probability': str(p), 'decimal': float(p)}, indent=2))
    else:
        parser.error('Supply --tree or --taxa.')

if __name__ == '__main__':
    main()
