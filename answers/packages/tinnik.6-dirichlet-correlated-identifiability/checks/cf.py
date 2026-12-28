#!/usr/bin/env python3
"""Exact quartet CFs under fixed or finitely mixed Dirichlet correlations.

Reference implementation of a first-merger computation, crediting the
correlated quartet recursion of Ane et al. (2024). Standard library only.
Inputs use x=exp(-edge_length), represented as rational numbers or strings.
No gene-tree inference, parameter estimation, or topology search is performed.
"""
from __future__ import annotations

import argparse
from collections import defaultdict, deque
from fractions import Fraction as F
from itertools import combinations, product
import json
from pathlib import Path


def fraction(x):
    return F(str(x))


def route_word(gamma, rho, word):
    """Probability of one labelled word, not its binomial multiplicity."""
    n = ones = 0
    weight = F(1)
    for b in word:
        base = gamma if b else 1 - gamma
        count = ones if b else n - ones
        weight *= base if n == 0 else ((1-rho)*base+rho*count)/(1+(n-1)*rho)
        n += 1
        ones += b
    return weight


def topology(i, j):
    pair = frozenset((i, j))
    if pair in (frozenset((0, 1)), frozenset((2, 3))):
        return 0
    if pair in (frozenset((0, 2)), frozenset((1, 3))):
        return 1
    return 2


def validate(data):
    edges = []
    parents, children = defaultdict(list), defaultdict(list)
    nodes = set()
    for i, raw in enumerate(data['edges']):
        u, v = str(raw['parent']), str(raw['child'])
        x = fraction(raw['x'])
        if u == v or not 0 <= x <= 1:
            raise ValueError('Edges must have different endpoints and 0 <= x <= 1')
        edge = (u, v, x, i)
        edges.append(edge)
        parents[v].append(edge)
        children[u].append(edge)
        nodes.update((u, v))
    roots = [v for v in nodes if not parents[v]]
    if len(roots) != 1:
        raise ValueError('Expected one root')
    root = roots[0]
    remaining = {v: len(children[v]) for v in nodes}
    ready = deque(sorted(v for v in nodes if not remaining[v]))
    order = []
    while ready:
        v = ready.popleft()
        order.append(v)
        for u, _, _, _ in parents[v]:
            remaining[u] -= 1
            if remaining[u] == 0:
                ready.append(u)
    if len(order) != len(nodes):
        raise ValueError('Network is not acyclic')
    for v in nodes:
        indeg, outdeg = len(parents[v]), len(children[v])
        allowed = (indeg, outdeg) in ((1, 0), (1, 2), (2, 1))
        if v == root:
            allowed = indeg == 0 and outdeg == 2
        if not allowed:
            raise ValueError(f'Nonbinary vertex {v}: indegree={indeg}, outdegree={outdeg}')
    leaves = {v for v in nodes if not children[v]}
    taxa = tuple(map(str, data['taxa']))
    if len(taxa) != 4 or len(set(taxa)) != 4 or not set(taxa) <= leaves:
        raise ValueError('taxa must name four distinct leaves in the stated output order')
    hybrids = {}
    for v in nodes:
        if len(parents[v]) == 2:
            row = data['hybrids'][v]
            gamma = fraction(row['gamma'])
            if not 0 <= gamma <= 1:
                raise ValueError('Inheritance gamma must lie in [0,1]')
            hybrids[v] = gamma
    return parents, order, root, taxa, hybrids


def component_cf(data, correlations, reverse_parent_order=False):
    parents, order, root, taxa, hybrids = validate(data)
    active = {taxa: F(1)}
    cf = [F(0), F(0), F(0)]
    maximum_states = 1

    def transport(positions, weight, tokens, edge):
        """Absorb on the first merger in this edge, otherwise move its tokens."""
        u, _, x, _ = edge
        pairs = tuple(combinations(tokens, 2))
        survival = x ** len(pairs)
        if pairs:
            each = weight * (1-survival) / len(pairs)
            for i, j in pairs:
                cf[topology(i, j)] += each
        moved = list(positions)
        for i in tokens:
            moved[i] = u
        return tuple(moved), weight * survival

    for v in order:
        if v == root:
            break
        incoming = parents[v]
        updated = defaultdict(F)
        for positions, weight in active.items():
            tokens = tuple(i for i, pos in enumerate(positions) if pos == v)
            if len(incoming) == 1:
                pos, w = transport(positions, weight, tokens, incoming[0])
                updated[pos] += w
            else:
                gamma = hybrids[v]
                rho = fraction(correlations.get(v, 0))
                if not 0 <= rho <= 1:
                    raise ValueError('Correlation must lie in [0,1]')
                for word in product((0, 1), repeat=len(tokens)):
                    w = weight * route_word(gamma, rho, word)
                    if not w:
                        continue
                    pos = positions
                    groups = {b: tuple(i for i, bit in zip(tokens, word) if bit == b)
                              for b in (0, 1)}
                    for b in ((1, 0) if reverse_parent_order else (0, 1)):
                        pos, w = transport(pos, w, groups[b], incoming[b])
                    updated[pos] += w
        active = {p: w for p, w in updated.items() if w}
        maximum_states = max(maximum_states, len(active))
    for positions, weight in active.items():
        if any(pos != root for pos in positions):
            raise AssertionError('Topological processing did not bring all survivors to the root')
        for i in range(3):
            cf[i] += weight / 3
    assert sum(cf) == 1 and min(cf) >= 0
    return tuple(cf), maximum_states


def solve(data):
    components = data.get('mixture', [{'weight': 1, 'rho': data.get('rho', {})}])
    weights = [fraction(row['weight']) for row in components]
    if min(weights, default=F(-1)) < 0 or sum(weights) != 1:
        raise ValueError('Mixture weights must be nonnegative and sum exactly to one')
    cf = [F(0), F(0), F(0)]
    states = 0
    for w, row in zip(weights, components):
        values, count = component_cf(data, row['rho'])
        states = max(states, count)
        cf = [a+w*b for a, b in zip(cf, values)]
    return {'taxa': data['taxa'], 'CF': list(map(str, cf)),
            'noncut': len(set(cf)) == 3,
            'max_active_states': states,
            'scope': 'Exact CF calculation for supplied rational parameters; no identifiability certificate at a specific nongeneric input is implied.'}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('input', type=Path)
    args = parser.parse_args()
    print(json.dumps(solve(json.loads(args.input.read_text())), indent=2))


if __name__ == '__main__':
    main()
