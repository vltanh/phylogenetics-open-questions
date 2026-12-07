"""Exact minimum LCA realizations under Lindeberg et al., Definition 4.

Labels are 0,...,n-1. A singleton x is encoded by the pair (x,x).
The witness is the reachability graph with all its strict arcs, parent first.
"""
from itertools import combinations


def closure(rows):
    result = rows[:]
    for i, reach in enumerate(result):
        for j, targets in enumerate(result):
            if targets >> i & 1:
                result[j] |= reach
    return result


def partition_names(size, prefix=(), used=0):
    if len(prefix) == size:
        yield prefix
        return
    for name in range(used + 1):
        yield from partition_names(size, prefix + (name,), max(used, name + 1))


def requirements(n, relation):
    if type(n) is not int or n < 1:
        raise ValueError("the taxon count must be a positive integer")
    def pair(p):
        if len(p) != 2 or any(type(i) is not int or not 0 <= i < n for i in p):
            raise ValueError("expected a pair of taxon indices")
        return tuple(sorted(p))
    relation = {(pair(p), pair(q)) for p, q in relation}
    support = sorted({p for edge in relation for p in edge})
    pos = {p: i for i, p in enumerate(support)}
    reachable = [0] * len(support)
    for p, q in relation:
        reachable[pos[p]] |= 1 << pos[q]
    reachable = closure(reachable)
    comparisons = [(p, q, bool(reachable[pos[q]] >> pos[p] & 1))
                   for p, q in sorted(relation)]
    return [p for p in support if p[0] != p[1]], comparisons


def saturate(n, pairs, comparisons, names, root):
    # Each row is the set of ancestors, including the vertex itself.
    size = max([n - 1, *names, -1 if root is None else root]) + 1
    above = [1 << i for i in range(size)]
    mu = dict(zip(pairs, names))
    def node(p):
        return p[0] if p[0] == p[1] else mu[p]
    for (a, b), v in mu.items():
        above[a] |= 1 << v
        above[b] |= 1 << v
    for p, q, equal in comparisons:
        i, j = node(p), node(q)
        if equal != (i == j):
            return None
        above[i] |= 1 << j
    if root is not None:
        above = [row | 1 << root for row in above]
    while True:
        above = closure(above)
        previous = above[:]
        for (a, b), v in mu.items():
            above[v] |= above[a] & above[b]
        if previous == above:
            break
    for i, j in combinations(range(size), 2):
        if above[i] >> j & above[j] >> i & 1:
            return None
    leaf_mask = (1 << n) - 1
    if any((anc & leaf_mask) & ~(1 << i) for i, anc in enumerate(above)):
        return None
    return [(j, i) for i, anc in enumerate(above) for j in range(size)
            if i != j and anc >> j & 1]


def minimum(n, relation, network=False):
    """Return (number of vertices, arcs) of an optimum, or None."""
    pairs, comparisons = requirements(n, relation)
    best = None
    for ids in partition_names(len(pairs)):
        names = tuple(n + i for i in ids)
        size = max(names, default=n - 1) + 1
        if network:
            roots = [0] if n == 1 else range(n, size + 1)
        else:
            roots = [None]
        for root in roots:
            count = size + (root == size)
            if best is not None and count >= best[0]:
                continue
            arcs = saturate(n, pairs, comparisons, names, root)
            if arcs is not None:
                best = count, arcs
    return best


def coloring_relation(n, edges):
    """Graph vertex i has two distinct labels 2i,2i+1."""
    relation = set()
    for i, j in edges:
        if i == j or min(i, j) < 0 or max(i, j) >= n:
            raise ValueError("expected two distinct graph vertices")
        top = tuple(sorted((2*i, 2*j)))
        for v in (i, j):
            relation.add(((2*v, 2*v+1), top))
    return relation
