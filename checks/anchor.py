"""Weighted multiple alignment of singleton rows against one arbitrary anchor.

Rows are numbered from zero with the anchor at zero. Supported pairs (i,j),
i < j, carry callable weighted metrics; None denotes the gap.
"""
from collections import Counter, deque


def labeling(anchor, singleton, pairs):
    if not anchor:
        raise ValueError("the anchor must be nonempty")
    counts = Counter(anchor)
    labels = tuple(counts)
    unary = [[0] * len(labels) for _ in singleton]
    edges = []
    constant = 0
    for (i, j), dist in pairs.items():
        if i == 0:
            gap_cost = sum(q * dist(a, None) for a, q in counts.items())
            unary[j - 1] = [gap_cost - dist(a, None) + dist(a, singleton[j - 1])
                            for a in labels]
        else:
            x, y = singleton[i - 1], singleton[j - 1]
            base = dist(x, y)
            constant += base
            edges.append((i - 1, j - 1, dist(x, None) + dist(None, y) - base))
    return labels, constant, unary, edges


def energy(params, f):
    _, constant, unary, edges = params
    return (constant + sum(row[label] for row, label in zip(unary, f)) +
            sum(c for i, j, c in edges if f[i] != f[j]))


def mincut(n, arcs, source, sink):
    """Edmonds--Karp with exact capacities over caller-supplied numeric type."""
    residual = [{} for _ in range(n)]
    for u, v, c in arcs:
        residual[u][v] = residual[u].get(v, 0) + c
        residual[v].setdefault(u, 0)
    while True:
        parent = {source: source}
        queue = deque([source])
        while queue and sink not in parent:
            u = queue.popleft()
            for v, c in residual[u].items():
                if c > 0 and v not in parent:
                    parent[v] = u
                    queue.append(v)
        if sink not in parent:
            return set(parent)
        path = []
        v = sink
        while v != source:
            path.append((parent[v], v))
            v = parent[v]
        pushed = min(residual[u][v] for u, v in path)
        for u, v in path:
            residual[u][v] -= pushed
            residual[v][u] += pushed


def binary_alignment(anchor, singleton, pairs):
    params = labeling(anchor, singleton, pairs)
    labels, _, unary, edges = params
    n = len(singleton)
    if len(labels) == 1:
        choices = [0] * n
    elif len(labels) == 2:
        arcs = [(n, i, b) for i, (_, b) in enumerate(unary)]
        arcs.extend((i, n + 1, a) for i, (a, _) in enumerate(unary))
        for i, j, c in edges:
            arcs.extend([(i, j, c), (j, i, c)])
        left = mincut(n + 2, arcs, n, n + 1)
        choices = [int(i not in left) for i in range(n)]
    else:
        raise ValueError("exact cut solver requires at most two anchor symbols")
    positions = {a: anchor.index(a) for a in labels}
    cols = [tuple([a] + [x if p == positions[labels[f]] else None
                          for x, f in zip(singleton, choices)])
            for p, a in enumerate(anchor)]
    return energy(params, choices), cols


def contract_isolating(n, edge_list):
    """Terminals are 0,1,2. Keep parallel edges by occurrence."""
    vertices = set(range(n))
    edges = list(edge_list)
    owner = list(range(n))
    for t in range(3):
        arcs = [(u, v, 1) for e in edges for u, v in (e, e[::-1])]
        arcs.extend((j, n, len(edges) + 1) for j in range(3) if j != t)
        side = mincut(n + 1, arcs, t, n) & vertices
        owner = [t if i in side else i for i in owner]
        edges = [(t if u in side else u, t if v in side else v) for u, v in edges
                 if not (u in side and v in side)]
        vertices -= side - {t}
    number = {v: i for i, v in enumerate(sorted(vertices))}
    return (len(vertices), [(number[u], number[v]) for u, v in edges],
            [number[v] for v in owner])


def gadget(n, edges):
    """Return singleton letters and positively weighted row pairs for anchor 012."""
    letters = ["0"] * n
    supported = []
    for u, v in edges:
        letters.append("0")
        j = len(letters)
        supported.extend([(u + 1, j), (v + 1, j)])
    degrees = [sum(t in e for e in edges) for t in range(3)]
    for t, d in enumerate(degrees):
        for _ in range(2 * d):
            letters.append(str(t))
            j = len(letters)
            supported.extend([(0, j), (t + 1, j)])
    return letters, supported, degrees
