#!/usr/bin/env python3
"""Independent adjacency-list checks; no Lean definitions are evaluated here.

For each small taxon set, compare every attainable original-quartet truth
profile before and after adding the required padding quartets. Equality of
these sets implies compatibility equivalence for every quartet input on the
old taxa, not just for one selected compatible tree.
"""
from itertools import combinations
from collections import deque


def trees(n):
    if n < 3:
        raise ValueError('at least three leaves required')
    level = [{-1: {0, 1, 2}, 0: {-1}, 1: {-1}, 2: {-1}}]
    for leaf in range(3, n):
        following = []
        for graph in level:
            for u, v in [(u, v) for u in graph for v in graph[u] if u < v]:
                g = {w: set(nb) for w, nb in graph.items()}
                t = -(leaf - 1)
                g[u].remove(v)
                g[v].remove(u)
                g[u].add(t)
                g[v].add(t)
                g[t] = {u, v, leaf}
                g[leaf] = {t}
                following.append(g)
        level = following
    return level


def path(g, a, b):
    parent = {a: None}
    queue = deque([a])
    while queue:
        u = queue.popleft()
        if u == b:
            break
        for v in g[u]:
            if v not in parent:
                parent[v] = u
                queue.append(v)
    out = set()
    v = b
    while v is not None:
        out.add(v)
        v = parent[v]
    return out


def displays(g, q):
    a, b, c, d = q
    return path(g, a, b).isdisjoint(path(g, c, d))


def all_quartets(n):
    out = []
    for a, b, c, d in combinations(range(n), 4):
        out.extend([(a, b, c, d), (a, c, b, d), (a, d, b, c)])
    return out


def profile(g, qs):
    return sum(int(displays(g, q)) << i for i, q in enumerate(qs))


def ordinary_edges(qs, x=0, y=1):
    out = set()
    for q in qs:
        out.update(tuple(sorted(e)) for e in combinations([v for v in q if v not in (x, y)], 2))
    return out


def check(n, p):
    old = trees(n)
    extended = trees(n + 2*p)
    qs = all_quartets(n)
    pads = [(0, 2, n+2*i, n+2*i+1) for i in range(p)]
    expected = {profile(g, qs) for g in old}
    observed = {profile(g, qs) for g in extended if all(displays(g, q) for q in pads)}
    assert expected == observed, (n, p, expected ^ observed)
    for q in pads:
        assert len(set(q)) == 4 and 0 in q and 1 not in q
    edges = ordinary_edges(pads)
    for v in range(n, n + 2*p):
        assert (2, v) in edges
    assert len(set(v for q in pads for v in q) - set(range(n))) == 2*p
    print(f'n={n}, p={p}: {len(old)} old trees, {len(extended)} padded trees; '
          f'all {len(expected)} quartet profiles preserved '
          f'(covers all 2^{len(qs)} original input subsets)')


def main():
    for n, p in [(4, 0), (4, 1), (4, 2), (5, 1)]:
        check(n, p)
    print('All independent graph/path checks passed.')


if __name__ == '__main__':
    main()
