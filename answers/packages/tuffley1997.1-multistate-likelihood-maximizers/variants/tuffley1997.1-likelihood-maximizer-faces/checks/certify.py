#!/usr/bin/env python3
"""Exact two-endpoint certificate for a uniform random-cluster likelihood.

Input JSON: {"edges": [[u,v], ...], "states": {"leaf":"state", ...},
             "q": ["0", "1/2", "1", ...], "r": 4}.
Node identifiers must be strings. Input must be a connected tree.
The O(|V|r) unit-cost Sankoff routine supplies the classical parsimony score;
the two endpoint component traversals take O(|V|+|E|).
"""
from fractions import Fraction
from collections import defaultdict
import argparse, json


def components(edges, states, deleted):
    vertices = set(states)
    for u, v in edges:
        vertices.update((u, v))
    adj = {v: [] for v in vertices}
    for i, (u, v) in enumerate(edges):
        if i not in deleted:
            adj[u].append(v)
            adj[v].append(u)
    seen, occupied, compatible = set(), 0, True
    for v in vertices:
        if v in seen:
            continue
        seen.add(v)
        stack, colors = [v], set()
        while stack:
            w = stack.pop()
            if w in states:
                colors.add(states[w])
            for z in adj[w]:
                if z not in seen:
                    seen.add(z)
                    stack.append(z)
        occupied += bool(colors)
        compatible = compatible and len(colors) <= 1
    return compatible, occupied


def parsimony(edges, states, r):
    vertices = set(states)
    adj = defaultdict(list)
    for u, v in edges:
        vertices.update((u, v))
        adj[u].append(v)
        adj[v].append(u)
    if not vertices:
        if edges:
            raise ValueError('invalid empty tree')
        return 0
    if len(edges) != len(vertices) - 1:
        raise ValueError('input must be a tree')
    root = next(iter(vertices))
    order, parent = [root], {root: None}
    for v in order:
        for w in adj[v]:
            if w == parent[v]:
                continue
            if w in parent:
                raise ValueError('input contains a cycle')
            parent[w] = v
            order.append(w)
    if len(order) != len(vertices):
        raise ValueError('input is disconnected')
    palette = list(dict.fromkeys(states.values()))
    if len(palette) > r:
        raise ValueError('more observed states than the alphabet size')
    # Unobserved alphabet states cannot improve a unit-cost labeling: one may
    # replace every component of an unused state by an adjacent observed state.
    # Keeping all r states also makes the recurrence direct and unambiguous.
    palette += [object() for _ in range(r - len(palette))]
    infinity = len(edges) + 1
    costs = {}
    for v in reversed(order):
        cv = [0 if v not in states or states[v] == s else infinity for s in palette]
        for w in adj[v]:
            if parent.get(w) == v:
                child = costs[w]
                one_change = 1 + min(child)
                cv = [a + min(b, one_change) for a, b in zip(cv, child)]
        costs[v] = cv
    return min(costs[root])


def certificate(edges, states, q, r):
    if r < 2 or len(q) != len(edges) or any(x < 0 or x > 1 for x in q):
        raise ValueError('require r >= 2 and one probability in [0,1] per edge')
    score = parsimony(edges, states, r)
    minimum = score + 1 if states else 0
    forced = {i for i, x in enumerate(q) if x == 1}
    possible = {i for i, x in enumerate(q) if x > 0}
    compatible, _ = components(edges, states, forced)
    _, upper_count = components(edges, states, possible)
    return {
        'maximizer': compatible and upper_count == minimum,
        'forced_deletions': sorted(forced),
        'possible_deletions': sorted(possible),
        'minimum_observed_components': minimum,
        'forced_forest_compatible': compatible,
        'possible_forest_observed_components': upper_count,
        'maximum_likelihood': str(Fraction(1, r ** minimum)),
        'free_edges': sorted(possible - forced),
        'containing_face_dimension': len(possible - forced),
    }


def likelihood(edges, states, q, r):
    ans = Fraction(0)
    for mask in range(1 << len(edges)):
        deleted = {i for i in range(len(edges)) if mask >> i & 1}
        ok, blocks = components(edges, states, deleted)
        if not ok:
            continue
        w = Fraction(1)
        for i, p in enumerate(q):
            w *= p if i in deleted else 1 - p
        ans += w / r ** blocks
    return ans


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('input', help='JSON input file')
    args = parser.parse_args()
    with open(args.input) as f:
        data = json.load(f)
    result = certificate(data['edges'], data['states'], list(map(Fraction, data['q'])), data['r'])
    print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
