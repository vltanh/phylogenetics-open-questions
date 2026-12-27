#!/usr/bin/env python3
"""Exact two-forest test for a single character on a finite tree.

Input JSON: {"r": 4, "vertices": [0,1,2,3], "edges": [[0,1],[0,2],[0,3]],
             "states": {"1":0,"2":1,"3":2}, "q": ["1","1","1/2"]}
Here q = r*p is the reset probability, not the probability of an actual change.
This Python implementation is tested against exact exhaustive sums; the Lean
project proves the mathematical specification, not the Python interpreter.
"""
from fractions import Fraction
from itertools import product
import argparse
import json


def components(vertices, edges, cuts):
    adjacency = {v: [] for v in vertices}
    for i, (u, v) in enumerate(edges):
        if i not in cuts:
            adjacency[u].append(v)
            adjacency[v].append(u)
    component = {}
    for root in vertices:
        if root in component:
            continue
        component[root] = root
        pending = [root]
        while pending:
            vertex = pending.pop()
            for neighbor in adjacency[vertex]:
                if neighbor not in component:
                    component[neighbor] = root
                    pending.append(neighbor)
    return component


def cut_summary(vertices, edges, states, cuts):
    comp = components(vertices, edges, cuts)
    colors = {}
    for v, s in states.items():
        colors.setdefault(comp[v], set()).add(s)
    return all(len(s) <= 1 for s in colors.values()), len(colors)


def parsimony(vertices, edges, states, r):
    if not vertices:
        raise ValueError("A tree must have at least one vertex")
    if len(edges) != len(vertices) - 1:
        raise ValueError("The implementation expects a tree")
    adj = {v: [] for v in vertices}
    for u, v in edges:
        if u not in adj or v not in adj or u == v:
            raise ValueError("Invalid edge")
        adj[u].append(v)
        adj[v].append(u)
    parent = {vertices[0]: None}
    order = [vertices[0]]
    for v in order:
        for u in adj[v]:
            if u == parent[v]:
                continue
            if u in parent:
                raise ValueError("The implementation expects an acyclic tree")
            parent[u] = v
            order.append(u)
    if len(order) != len(vertices):
        raise ValueError("The implementation expects a connected tree")
    inf = len(edges) + len(vertices) + 1
    costs = {}
    for v in reversed(order):
        c = [0 if v not in states or states[v] == s else inf for s in range(r)]
        for u in adj[v]:
            if parent.get(u) == v:
                switch = min(costs[u]) + 1
                c = [x + min(costs[u][s], switch) for s, x in enumerate(c)]
        costs[v] = c
    return min(costs[vertices[0]])


def classify(vertices, edges, states, r, q):
    if r < 2 or len(q) != len(edges):
        raise ValueError("Require r>=2 and one parameter per edge")
    if len(set(vertices)) != len(vertices):
        raise ValueError("Vertex labels must be distinct")
    if any(v not in vertices or not 0 <= s < r for v, s in states.items()):
        raise ValueError("Invalid observed vertex or state")
    q = [Fraction(x) for x in q]
    if any(x < 0 or x > 1 for x in q):
        raise ValueError("Require reset probabilities in [0,1]")
    score = parsimony(vertices, edges, states, r)
    minimum = score + 1 if states else 0
    saturated = {i for i, x in enumerate(q) if x == 1}
    positive = {i for i, x in enumerate(q) if x > 0}
    valid, _ = cut_summary(vertices, edges, states, saturated)
    _, count = cut_summary(vertices, edges, states, positive)
    return {"maximizes": valid and count == minimum,
            "parsimony": score, "minimum_observed_components": minimum,
            "maximum_likelihood": str(Fraction(1, r) ** minimum),
            "saturated_cuts_valid": valid,
            "positive_cut_component_count": count,
            "saturated_edges": sorted(saturated),
            "positive_edges": sorted(positive)}


def exact_likelihood(vertices, edges, states, r, q):
    """Exponential reference sum, used only by the regression checks."""
    total = Fraction(0)
    for bits in product((0, 1), repeat=len(edges)):
        cuts = {i for i, b in enumerate(bits) if b}
        valid, count = cut_summary(vertices, edges, states, cuts)
        if not valid:
            continue
        term = Fraction(1, r) ** count
        for b, x in zip(bits, q):
            term *= x if b else 1 - x
        total += term
    return total


def pruning_likelihood(vertices, edges, states, r, q):
    """Independent Markov-state sum (tree input only)."""
    total = Fraction(0)
    for assignment in product(range(r), repeat=len(vertices)):
        a = dict(zip(vertices, assignment))
        if any(a[v] != s for v, s in states.items()):
            continue
        term = Fraction(1, r)
        for (u, v), x in zip(edges, q):
            term *= 1 - x + x / r if a[u] == a[v] else x / r
        total += term
    return total


def verify():
    # Include unobserved internal components, missing observations, internal
    # observations, arbitrary state counts, and genuine fractional plateaus.
    cases = [([0,1,2,3], [(0,1),(0,2),(0,3)], {1:0,2:1,3:2}, 3),
             ([0,1,2,3], [(0,1),(0,2),(0,3)], {1:0,2:0,3:1}, 4),
             ([0,1,2,3], [(0,1),(1,2),(2,3)], {0:0,3:1}, 2),
             ([0,1,2,3], [(0,1),(1,2),(2,3)], {0:0,1:1,3:0}, 3),
             ([0,1,2,3], [(0,1),(0,2),(0,3)], {}, 2),
             ([0], [], {0:0}, 2)]
    checked = 0
    for vertices, edges, states, r in cases:
        for q in product((Fraction(0), Fraction(1, 3), Fraction(1)), repeat=len(edges)):
            result = classify(vertices, edges, states, r, q)
            actual = exact_likelihood(vertices, edges, states, r, q)
            direct = pruning_likelihood(vertices, edges, states, r, q)
            assert actual == direct, (vertices, states, q, actual, direct)
            assert result['maximizes'] == (actual == Fraction(result['maximum_likelihood']))
            checked += 1
    print(f"Verified {checked} exact parameter cases against both independent sums.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('input', nargs='?', help='Input JSON file')
    parser.add_argument('--verify', action='store_true')
    args = parser.parse_args()
    if args.verify:
        verify()
        return
    if args.input:
        with open(args.input) as stream:
            data = json.load(stream)
    else:
        data = {'r':3, 'vertices':[0,1,2,3], 'edges':[[0,1],[0,2],[0,3]],
                'states':{'1':0,'2':1,'3':2}, 'q':['1','1','1/2']}
    states = {int(v): s for v, s in data['states'].items()}
    print(json.dumps(classify(data['vertices'], data['edges'], states,
                              data['r'], data['q']), indent=2))


if __name__ == '__main__':
    main()
