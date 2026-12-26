"""Independent primitive CFI graph model and exact isomorphism checker.
These finite checks are not a proof of the infinite family.
"""
from collections import Counter, defaultdict
from itertools import combinations, product
import json


def caterpillar(r):
    assert r >= 3
    adj = {v: [] for v in range(r - 2)}
    for v in range(r - 3):
        adj[v].append(v + 1)
        adj[v + 1].append(v)
    leaf = 0
    for v in adj:
        while len(adj[v]) < 3:
            adj[v].append(('x', leaf))
            leaf += 1
    assert leaf == r
    return adj


def ordered_edge(a, b):
    return tuple(sorted((a, b), key=repr))


def adjacency(edges):
    out = defaultdict(set)
    for a, b in edges:
        assert a != b
        out[a].add(b)
        out[b].add(a)
    return dict(out)


def suppress(edges, vertex):
    adj = adjacency(edges)
    assert len(adj[vertex]) == 2
    a, b = adj[vertex]
    out = [e for e in edges if vertex not in e]
    out.append(ordered_edge(a, b))
    assert len(out) == len(set(out)), 'Unexpected parallel edges in this family'
    return out


def build(tree, charges):
    edges = []
    for v, ports in tree.items():
        for state in product(range(2), repeat=3):
            if sum(state) % 2 == charges.get(v, 0):
                for i in range(3):
                    edges.append(ordered_edge(('m', v, state), ('p', v, i, state[i])))
        for i, w in enumerate(ports):
            if isinstance(w, tuple):
                edges.append(ordered_edge(w, ('p', v, i, 0)))
            elif v < w:
                j = tree[w].index(v)
                for b in range(2):
                    edges.append(ordered_edge(('p', v, i, b), ('p', w, j, b)))
    for v, ports in tree.items():
        for i, w in enumerate(ports):
            if isinstance(w, tuple):
                edges = suppress(edges, ('p', v, i, 1))
    return tuple(sorted(edges, key=repr))


def delete_leaf(edges, x):
    adj = adjacency(edges)
    assert len(adj[x]) == 1
    p, = adj[x]
    return tuple(sorted(suppress([e for e in edges if x not in e], p), key=repr))


def path(tree, a, b):
    todo = [(a, [a])]
    while todo:
        v, visited = todo.pop()
        if v == b:
            return visited
        for w in tree[v]:
            if isinstance(w, int) and w not in visited:
                todo.append((w, visited + [w]))
    raise ValueError('Disconnected skeleton')


def deletion_map(tree, twist, x):
    v = next(v for v, ports in tree.items() if x in ports)
    route = path(tree, twist, v)
    flips = {v: [0, 0, 0] for v in tree}
    for a, b in zip(route, route[1:]):
        flips[a][tree[a].index(b)] = 1
        flips[b][tree[b].index(a)] = 1
    flips[v][tree[v].index(x)] = 1
    assert all(sum(f) % 2 == (u == twist) for u, f in flips.items())
    def image(node):
        if node[0] == 'x':
            return node
        if node[0] == 'p':
            _, u, i, bit = node
            return ('p', u, i, bit ^ flips[u][i])
        _, u, state = node
        return ('m', u, tuple(a ^ b for a, b in zip(state, flips[u])))
    return image


def components(vertices, edges):
    adj = {v: set() for v in vertices}
    for a, b in edges:
        adj[a].add(b)
        adj[b].add(a)
    unseen = set(vertices)
    out = []
    while unseen:
        start = unseen.pop()
        comp, todo = {start}, [start]
        while todo:
            v = todo.pop()
            new = adj[v] & unseen
            unseen -= new
            comp |= new
            todo.extend(new)
        out.append(comp)
    return out


def nontrivial_two_cuts(edges):
    vertices = adjacency(edges).keys()
    out = set()
    for i, j in combinations(range(len(edges)), 2):
        cc = components(vertices, [e for k, e in enumerate(edges) if k not in (i, j)])
        if len(cc) == 2 and all(sum(v[0] == 'x' for v in c) >= 2 for c in cc):
            out.add(frozenset((edges[i], edges[j])))
    return out


def isomorphic(edges_a, edges_b, labels_a=None, labels_b=None):
    """Exact individualization/refinement with final adjacency verification."""
    ga, gb = adjacency(edges_a), adjacency(edges_b)
    if len(ga) != len(gb) or len(edges_a) != len(edges_b):
        return False
    def initial(g, labels):
        if labels is None:
            labels={v:v[1] for v in g if v[0]=='x'}
        return {v: ('leaf', labels[v]) if v in labels else ('internal', len(g[v])) for v in g}
    def rec(ca, cb):
        while True:
            signatures = [{v: (c[v], tuple(sorted((c[w] for w in g[v]), key=repr))) for v in g}
                          for g, c in [(ga, ca), (gb, cb)]]
            palette = {s: i for i, s in enumerate(sorted(set(signatures[0].values()) |
                                                       set(signatures[1].values()), key=repr))}
            na, nb = [{v: palette[s] for v, s in ss.items()} for ss in signatures]
            if Counter(na.values()) != Counter(nb.values()):
                return False
            stable = len(set(na.values())) == len(set(ca.values()))
            ca, cb = na, nb
            if stable:
                break
        groups = defaultdict(list)
        for v, c in ca.items():
            groups[c].append(v)
        cells = [cell for cell in groups.values() if len(cell) > 1]
        if not cells:
            reverse = {c: v for v, c in cb.items()}
            f = {v: reverse[c] for v, c in ca.items()}
            return {ordered_edge(f[a], f[b]) for a, b in edges_a} == set(edges_b)
        cell = min(cells, key=len)
        a = cell[0]
        fresh = max(ca.values()) + 1
        for b in [v for v, c in cb.items() if c == ca[a]]:
            na, nb = dict(ca), dict(cb)
            na[a] = nb[b] = fresh
            if rec(na, nb):
                return True
        return False
    return rec(initial(ga, labels_a), initial(gb, labels_b))

