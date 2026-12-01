#!/usr/bin/env python3
"""Independent finite checks on actual event trees and directed graphs.

This constructs Definition 7's MUL-tree, performs Definition 5's terminal-arc
quotient, and performs Definition 10's monochromatic-region replacement.
It independently searches the full binary Q² reconciliation relation (including
same-child separation). It does not invoke Lean or infer proofs from test cases.
"""
from collections import Counter, defaultdict
from functools import lru_cache
import json
from pathlib import Path


def triple(i):
    return ('A', ('B', 'C')) if i else (('A', 'B'), 'C')


def padded(k, i):
    t = triple(i)
    for j in reversed(range(k)):
        t = (f'X{j}', t)
    return t


def labels(t):
    return [t] if isinstance(t, str) else labels(t[0]) + labels(t[1])


def well_behaved(t):
    return isinstance(t, str) or (set(labels(t[0])) != set(labels(t[1]))
                                 and all(map(well_behaved, t)))


def graph_from_tree(t):
    """Keep occurrence identities and the full gene topology (Definition 7)."""
    edges, occurrence_labels = set(), {}
    serial = 0

    def visit(subtree):
        nonlocal serial
        node = ('gene', serial)
        serial += 1
        if isinstance(subtree, str):
            occurrence_labels[node] = subtree
        else:
            for child in subtree:
                edges.add((node, visit(child)))
        return node

    top = visit(t)
    edges.add(('root', top))
    return edges, occurrence_labels


def fold_final_arcs(t):
    """Subdivide repeated-species terminal arcs and identify their final arcs."""
    edges, occurrence_labels = graph_from_tree(t)
    counts = Counter(occurrence_labels.values())
    folded = set()
    for u, v in edges:
        if v not in occurrence_labels:
            folded.add((u, v))
        else:
            species = occurrence_labels[v]
            leaf = ('leaf', species)
            if counts[species] > 1:
                hybrid = ('hybrid', species)
                folded.update(((u, hybrid), (hybrid, leaf)))
            else:
                folded.add((u, leaf))
    return folded


def data(edges):
    vs = {v for e in edges for v in e}
    children, parents = defaultdict(set), defaultdict(set)
    for u, v in edges:
        children[u].add(v)
        parents[v].add(u)

    @lru_cache(None)
    def reach(v):
        return frozenset({v}.union(*(reach(w) for w in children[v])))

    for v in vs:
        reach(v)  # A cycle would fail the recursive computation.
    return vs, children, parents, reach


def check_network(edges, species):
    vs, children, parents, reach = data(edges)
    leaves = {('leaf', s) for s in species}
    assert not parents['root'] and len(children['root']) == 1
    top = next(iter(children['root']))
    assert len(parents[top]) == 1 and len(children[top]) >= 2
    assert reach('root') == vs
    assert {v for v in vs if not children[v]} == leaves
    hybrids = set()
    for v in vs:
        indeg, outdeg = len(parents[v]), len(children[v])
        assert indeg <= 2 and outdeg <= 2
        if v == 'root':
            continue
        if v in leaves:
            assert indeg == 1 and outdeg == 0
        elif indeg == 1:
            assert outdeg == 2
        else:
            assert indeg == 2 and outdeg == 1
            hybrids.add(v)
    return hybrids


def clean_monochromatic(edges, species):
    """Definition 10, with canonical names for replacement hybrid vertices."""
    vs, children, parents, reach = data(edges)
    new_edges = set(edges)
    for s in species:
        leaf = ('leaf', s)
        region = {v for v in vs if children[v]
                  and {w for w in reach(v) if not children[w]} == {leaf}}
        if not region:
            continue
        boundary = {u for v in region for u in parents[v] if u not in region}
        assert boundary
        new_edges = {(u, v) for u, v in new_edges if u not in region and v not in region}
        if len(boundary) == 1:
            new_edges.add((next(iter(boundary)), leaf))
        else:
            hybrid = ('hybrid', s)
            new_edges.update((u, hybrid) for u in boundary)
            new_edges.add((hybrid, leaf))
    return new_edges


def witness(k):
    edges = {('fork', 'left'), ('fork', 'right'),
             ('left', ('leaf', 'A')), ('left', 'h'),
             ('right', ('leaf', 'C')), ('right', 'h'), ('h', ('leaf', 'B'))}
    nxt = lambda j: ('stem', j) if j < k else 'fork'
    edges.add(('root', nxt(0)))
    for j in range(k):
        edges.update(((('stem', j), ('leaf', f'X{j}')), (('stem', j), nxt(j+1))))
    return edges


def reconcilable(edges, l, r):
    """Exhaustive dynamic programming over literal network vertex images."""
    vs, children, parents, reach = data(edges)

    @lru_cache(None)
    def fork(v, x, y):
        return any(a != b and x in reach(a) and y in reach(b)
                   for a in children[v] for b in children[v])

    @lru_cache(None)
    def realize(t):
        if isinstance(t, str):
            return frozenset({('leaf', t)})
        return frozenset(v for v in vs for x in realize(t[0]) for y in realize(t[1])
                         if x != v and y != v and x in reach(v) and y in reach(v)
                         and (fork(v, x, x) or fork(v, x, y) or fork(v, y, y)))

    return any(x in reach(v) and y in reach(v)
               for u, v in edges for x in realize(l) for y in realize(r))


def three_species_tree(t):
    edges, occurrence_labels = graph_from_tree(t)
    return {(u, ('leaf', occurrence_labels[v]) if v in occurrence_labels else v)
            for u, v in edges}


def main():
    cases = []
    for k in range(13):
        l, r = padded(k, False), padded(k, True)
        s = ['A', 'B', 'C'] + [f'X{j}' for j in range(k)]
        assert well_behaved(l) and well_behaved(r)
        assert Counter(labels(l) + labels(r)) == {x: 2 for x in s}
        f, n = fold_final_arcs((l, r)), witness(k)
        hf, hn = check_network(f, s), check_network(n, s)
        assert len(hf) == k+3 and len(hn) == 1
        assert len(data(f)[0]) == 4*(k+3)
        assert all(data(f)[1][h] == {('leaf', h[1])} for h in hf)
        assert clean_monochromatic(f, s) == f
        assert reconcilable(f, l, r) and reconcilable(n, l, r)
        cases.append({'species': k+3, 'genes': 2*(k+3), 'fold_hybrids': len(hf),
                      'witness_hybrids': len(hn), 'additive_gap': len(hf)-len(hn)})
    # All three rooted binary species trees fail on the base pair. The general
    # lower bound is the path proof in the manuscript and Facts.lean.
    for t in [(('A', 'B'), 'C'), (('A', 'C'), 'B'), ('A', ('B', 'C'))]:
        edges = three_species_tree(t)
        assert not reconcilable(edges, triple(False), triple(True))
    result = {'status': 'passed', 'species_range': [3, 15],
              'construction_cases': len(cases), 'base_tree_candidates': 3,
              'lean_compilation': 'not run', 'cases': cases}
    out = Path(__file__).with_name('results.json')
    out.write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps({k: v for k, v in result.items() if k != 'cases'}))


if __name__ == '__main__':
    main()
