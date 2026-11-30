#!/usr/bin/env python3
"""Independent finite checks of the explicit network and minor certificates.

These checks are supplementary; the unrestricted result is the Lean theorem.
Only Python's standard library is used.
"""
from collections import defaultdict, deque


def construct(n):
    assert n > 0
    incidences = [(i, j, b) for i in range(n) for j in range(n) for b in range(2)]
    serial = {p: k for k, p in enumerate(incidences)}
    m = len(incidences)
    arcs = set()
    vertices = {('tail',)}
    for p, k in serial.items():
        s, port, bud = ('s', k), ('p', *p), ('b', *p)
        i, j, b = p
        target = (i, j) if b == 0 else (j, i)
        h = ('h', *target)
        arcs.update(((s, port), (s, ('s', k + 1) if k + 1 < m else ('tail',)),
                     (port, bud), (port, h)))
        vertices.update((s, port, bud))
    for i in range(n):
        for j in range(n):
            h, tip = ('h', i, j), ('t', i, j)
            arcs.add((h, tip))
            vertices.update((h, tip))
    return vertices, arcs, incidences, serial


def reachable(adjacency, start, allowed=None):
    todo, seen = [start], {start}
    while todo:
        for v in adjacency[todo.pop()]:
            if v not in seen and (allowed is None or v in allowed):
                todo.append(v)
                seen.add(v)
    return seen


def verify(n):
    vertices, arcs, incidences, serial = construct(n)
    out, inc, und = (defaultdict(set) for _ in range(3))
    for u, v in arcs:
        out[u].add(v)
        inc[v].add(u)
        und[u].add(v)
        und[v].add(u)
    m = 2 * n * n
    root = ('s', 0)
    leaves = {v for v in vertices if not out[v]}
    hybrids = {v for v in vertices if len(inc[v]) == 2}
    assert len(vertices) == 8 * n * n + 1
    assert len(leaves) == 3 * n * n + 1
    assert len(hybrids) == n * n
    assert len(inc[root]) == 0 and len(out[root]) == 2
    assert reachable(out, root) == vertices
    for v in vertices - {root}:
        assert (len(inc[v]), len(out[v])) in {(1, 0), (1, 2), (2, 1)}
    for v in vertices - leaves:
        assert any(w not in hybrids for w in out[v])
    for v in hybrids:
        assert len(out[v]) == 1 and out[v] <= leaves
    rank = lambda v: v[1] if v[0] == 's' else (
        m if v[0] in {'p', 'tail'} else m + 1 if v[0] == 'h' else m + 2)
    time = lambda v: v[1] if v[0] == 's' else (
        m if v[0] in {'p', 'h'} else m + 1)
    assert all(time(v) == m + 1 for v in leaves)
    for u, v in arcs:
        assert rank(u) < rank(v)
        assert time(u) == time(v) if v in hybrids else time(u) < time(v)
    tree = defaultdict(set)
    for u, v in arcs:
        if v not in hybrids:
            tree[u].add(v)
            tree[v].add(u)
    for h in hybrids:
        p, q = tuple(inc[h])
        assert q in reachable(tree, p, vertices - {h})
    branches = []
    for i in range(n):
        branch = {('s', serial[p]) for p in incidences if p[0] == i}
        branch |= {('p', *p) for p in incidences if p[0] == i}
        branch |= {('h', i, j) for j in range(n)}
        assert branch and reachable(und, next(iter(branch)), branch) == branch
        branches.append(branch)
    for i in range(n):
        for j in range(i + 1, n):
            assert branches[i].isdisjoint(branches[j])
            assert ('h', i, j) in branches[i]
            assert ('p', j, i, 1) in branches[j]
            assert ('p', j, i, 1) in und[('h', i, j)]
    print(f'n={n:2}: {len(vertices):5} vertices, {len(leaves):4} leaves, '
          f'{len(hybrids):3} reticulations; all certificates valid')


if __name__ == '__main__':
    for n in range(1, 13):
        verify(n)
