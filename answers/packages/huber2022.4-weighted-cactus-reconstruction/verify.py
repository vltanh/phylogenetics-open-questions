#!/usr/bin/env python3
"""Independent path enumeration and exact graph isomorphism checks for reconstruction."""
from collections import deque
from fractions import Fraction as Q
from itertools import combinations, product
from random import Random

from reconstruct import (circle_realizations, read_pairs, reconstruct_circle, reconstruct_metric_tree,
                         reconstruct_sunlet, reconstruct_unicyclic, sunlet_realizations, unicyclic_realizations)


def network(group_sizes, gaps, weights, rng=None):
    """Build a graph by attaching rooted binary trees to prescribed cycle vertices."""
    n = sum(group_sizes)
    labels = tuple(f'taxon {i}' for i in range(n))
    ports = tuple(range(n, n + len(gaps)))
    edges = [(v, ports[(k+1) % len(ports)], Q(gaps[k])) for k, v in enumerate(ports)]
    vertex = n + len(ports)

    def descend(parent, leaves):
        nonlocal vertex
        if len(leaves) == 1:
            edges.append((parent, leaves[0], Q(next(weights))))
            return
        root = vertex
        vertex += 1
        edges.append((parent, root, Q(next(weights))))
        split = len(leaves) // 2 if rng is None else rng.randrange(1, len(leaves))
        descend(root, leaves[:split])
        descend(root, leaves[split:])

    first = 0
    for port, size in zip(ports, group_sizes):
        descend(port, list(range(first, first+size)))
        first += size
    return labels, edges


def adjacency(edges):
    vertices = {}
    for u, v, length in edges:
        vertices.setdefault(u, {})[v] = length
        vertices.setdefault(v, {})[u] = length
    return vertices


def path_multisets(labels, edges):
    """Traverse all simple paths separately for each taxon pair in the literal graph."""
    adj = adjacency(edges)

    def lengths(source, target, path):
        if source == target:
            return [Q(0)]
        return [w + rest for v, w in adj[source].items() if v not in path
                for rest in lengths(v, target, path | {v})]

    return {(labels[a], labels[b]): sorted(lengths(a,b,{a})) for a,b in combinations(range(len(labels)),2)}


def signature(labels, edges):
    """Recover each cut edge's leaf cluster and each cycle edge's incident port clusters."""
    adj = adjacency(edges)
    active = set(adj)
    degree = {v: len(adj[v]) for v in active}
    todo = deque(v for v in active if degree[v] == 1)
    while todo:
        u = todo.popleft()
        active.remove(u)
        for v in adj[u].keys() & active:
            degree[v] -= 1
            if degree[v] == 1:
                todo.append(v)
    assert len(active) >= 3
    tree_edges = []

    def branch(u, parent):
        leafset = {labels[u]} if u < len(labels) else set()
        for v,w in adj[u].items():
            if v == parent or v in active:
                continue
            child = branch(v, u)
            leafset.update(child)
            tree_edges.append((frozenset(child), w))
        return leafset

    groups = {v: frozenset(branch(v, None)) for v in active}
    ring_edges = [(frozenset((groups[u], groups[v])), w) for u,v,w in edges if u in active and v in active]
    return frozenset(tree_edges), frozenset(ring_edges)


def sunlet_signature(s):
    k = len(s.order)
    arms = frozenset((frozenset([x]), val) for x,val in zip(s.order,s.pendants))
    ring = frozenset((frozenset((frozenset([s.order[i]]), frozenset([s.order[(i+1) % k]]))), s.gaps[i])
                     for i in range(k))
    return arms, ring


def selected_taxon_order(labels, rng):
    result = list(labels)
    rng.shuffle(result)
    return result


def unique_case(group_sizes, gaps, weights, rng):
    labels, edges = network(group_sizes, gaps, weights, rng)
    obs = path_multisets(labels, edges)
    wanted = signature(labels, edges)
    ordered = selected_taxon_order(labels, rng)
    recovered = reconstruct_unicyclic(ordered, obs)
    assert signature(recovered.taxa, recovered.edges) == wanted
    assert len(recovered.ports) == len(gaps)
    if max(group_sizes) == 1:
        core = reconstruct_sunlet(ordered, obs)
        assert sunlet_signature(core) == wanted
        assert core.circumference == sum(gaps)
        delta = {p:max(ds)-min(ds) for p,ds in obs.items()}
        circle = reconstruct_circle(ordered,delta)
        assert circle.gaps == core.gaps and circle.order == core.order
        unordered = {frozenset(pair): value for pair,value in delta.items()}
        assert all(2*w == circle.circumference-unordered[p] for p,w in circle.distances().items())


def rationals(rng):
    while True:
        yield Q(rng.randrange(1,20), rng.randrange(1,7))


def constant(x):
    while True:
        yield Q(x)


def ambiguous_triangles():
    labels, edges = network([1,1,1], [Q(7,2), Q(5,2), 3], iter([2,3,4]))
    ds = path_multisets(labels, edges)
    sols = sunlet_realizations(labels, ds)
    assert [s.circumference for s in sols] == [5,9]
    assert [s.circumference for s in circle_realizations(labels,{p:max(v)-min(v) for p,v in ds.items()})] == [5,9]
    assert {s.circumference: sorted(s.pendants) for s in sols} == {5:[3,4,5], 9:[2,3,4]}
    assert len(unicyclic_realizations(labels, ds)) == 2

    # The smaller circle's representative arms allow a second core, but the
    # short stem of a multi-taxon branch prevents the larger circumference.
    labels, edges = network([2,1,1], [1,Q(1,2),Q(7,2)], iter([Q(1,4),3,4,2,3]))
    ds = path_multisets(labels, edges)
    reps = [labels[i] for i in (0,2,3)]
    assert len(sunlet_realizations(reps,{(a,b):ds[a,b] for a,b in combinations(reps,2)})) == 2
    full = unicyclic_realizations(labels, ds)
    assert len(full) == 1 and signature(labels,edges) == signature(full[0].taxa,full[0].edges)
    return 2


def invalid_examples():
    labels, edges = network([1]*4, [1]*4, constant(1))
    base = path_multisets(labels, edges)
    a,b,c,d = labels
    assert base[a,c][0] == base[a,c][1]  # antipodal leaves still have two paths
    bad = dict(base)
    del bad[a,b]
    try:
        reconstruct_sunlet(labels,bad)
        raise AssertionError('accepted incomplete pair observations')
    except ValueError:
        pass
    bad = dict(base)
    bad[a,b] = bad[b,c] = [1]
    try:
        reconstruct_unicyclic(labels,bad)
        raise AssertionError('accepted a nontransitive single-path relation')
    except ValueError:
        pass
    bad = dict(base)
    bad[a,b] = [Q(1,10), Q(1,5)]
    assert not sunlet_realizations(labels,bad)
    assert not unicyclic_realizations(labels,bad)
    return 3


def tree_splits(labels, edges):
    adj = adjacency(edges)
    leaves = frozenset(labels)
    result = set()
    for a,b,w in edges:
        visited = {b}
        todo = [a]
        while todo:
            v = todo.pop()
            visited.add(v)
            todo.extend(x for x in adj[v] if x not in visited)
        visited.remove(b)
        left = frozenset(labels[i] for i in visited if i < len(labels))
        result.add((frozenset((left,leaves-left)),w))
    return result


def helper_cases():
    graphs = [
        (2, [(0,1,Q(7,5))]),
        (3, [(0,3,2),(1,3,3),(2,3,4)]),
        (5, [(i,5,Q(i+1,2)) for i in range(5)]),
        (6, [(0,6,1),(1,6,3),(2,6,4),(3,7,1),(4,7,2),(5,7,5),(6,7,Q(1,3))]),
    ]
    for n, edges in graphs:
        labels = tuple(range(n))
        one = path_multisets(labels,edges)
        metric = {p:d[0] for p,d in one.items()}
        assert tree_splits(labels,edges) == tree_splits(labels,reconstruct_metric_tree(labels,metric))
    labels,table = read_pairs(('a','b'),{('b','a'):[2,1,2,4]},allowed=None)
    assert labels == ('a','b') and table[0,1] == (1,2,2,4)
    assert read_pairs(('a','b'),{('a','b'):[Q(5,3)]})[1][0,1] == (Q(5,3),)
    return len(graphs)+2


def main():
    rng = Random(299)
    sunlets = 0
    for n, cap in [(4,4),(5,3),(6,2)]:
        for gaps in product(range(1,cap+1), repeat=n):
            unique_case([1]*n, gaps, constant(1) if sunlets % 3 == 0 else rationals(rng), rng)
            sunlets += 1
    for i in range(60):
        n = rng.randint(4,10)
        gaps = [next(rationals(rng)) for _ in range(n)]
        if i % 3 == 0:
            gaps[-1] = 1 + sum(gaps)  # one cycle edge longer than the other arc
        unique_case([1]*n, gaps, rationals(rng), rng)
        sunlets += 1
    forests = 0
    for _ in range(150):
        ports = rng.randint(4,8)
        sizes = [rng.randint(1,4) for _ in range(ports)]
        sizes[0] = max(2,sizes[0])
        gaps = [rng.randint(1,5) for _ in range(ports)]
        unique_case(sizes, gaps, rationals(rng), rng)
        forests += 1
    triangles = ambiguous_triangles()
    invalid = invalid_examples()
    helpers = helper_cases()
    print(f'{sunlets} sunlets, {forests} networks with attached trees, '
          f'{triangles} three-port cases, {invalid} inconsistent inputs and {helpers} helper cases passed.')


if __name__ == '__main__':
    main()
