"""Exact O(N+n)-arithmetic MST summary on a positive weighted tree."""
from math import prod


def merge(a, b):
    if a is None: return b
    if b is None: return a
    if a[0] < b[0]: return a
    if b[0] < a[0]: return b
    return (a[0], a[1] + b[1], a[2])


def shift(a, w):
    return None if a is None else (a[0] + w, a[1], a[2])


def contacts(edges, taxa):
    """Return (twice radius, [(group size, representative), ...]) contacts.

    Taxa are distinct vertex labels; edges form a finite connected tree with
    positive exact lengths (e.g. int or Fraction). Dead branches are allowed.
    """
    taxa = set(taxa)
    assert taxa
    adj = {x: [] for x in taxa}
    for u, v, w in edges:
        assert w > 0
        adj.setdefault(u, []).append((v, w))
        adj.setdefault(v, []).append((u, w))
    root = next(iter(adj)); sentinel = object()
    parent = {root: sentinel}; order = [root]
    for v in order:
        for u, w in adj[v]:
            if u == parent[v]: continue
            assert u not in parent
            parent[u] = v; order.append(u)
    assert len(order) == len(adj)

    def own(v):
        return (0, 1, v) if v in taxa else None

    down = {}
    for v in reversed(order):
        s = own(v)
        for u, w in adj[v]:
            if parent[u] == v: s = merge(s, shift(down[u], w))
        down[v] = s
    up = {root: None}; out = []
    for v in order:
        branches = [up[v] if u == parent[v] else shift(down[u], w)
                    for u, w in adj[v]]
        prefix = [own(v)]
        for b in branches: prefix.append(merge(prefix[-1], b))
        suffix = [None] * (len(branches) + 1)
        for j in reversed(range(len(branches))):
            suffix[j] = merge(branches[j], suffix[j+1])
        if prefix[-1] is not None:
            r = prefix[-1][0]
            groups = [b[1:] for b in branches if b is not None and b[0] == r]
            if r > 0 and len(groups) >= 2: out.append((2*r, groups))
        for j, (u, w) in enumerate(adj[v]):
            if parent[u] != v: continue
            a = merge(prefix[j], suffix[j+1]); b = down[u]
            up[u] = shift(a, w)
            if a is not None and b is not None and 0 < w + b[0] - a[0] < 2*w:
                out.append((w+a[0]+b[0], [a[1:], b[1:]]))
    return out


def mst_summary(edges, taxa):
    pts = contacts(edges, taxa)
    weight = sum(w*(len(gs)-1) for w, gs in pts)
    count = prod(prod(a for a, _ in gs)*sum(a for a, _ in gs)**(len(gs)-2)
                 for _, gs in pts)
    witness = [(gs[0][1], b) for _, gs in pts for _, b in gs[1:]]
    return weight, count, witness
