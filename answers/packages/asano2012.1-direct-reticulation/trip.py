"""Combine direct reachable keys with strict descendants for unweighted tripartitions."""
from fractions import Fraction

from solve import keys


def dominator_tree(parents):
    """Insert vertices in topological order. Binary lifting computes the parent."""
    n = len(parents)
    height = n.bit_length()
    up = [[0] * height for _ in range(n)]
    depth = [0] * n
    tree = [[] for _ in range(n)]

    def meet(u, v):
        if depth[u] < depth[v]:
            u, v = v, u
        gap = depth[u] - depth[v]
        for j in range(height):
            if gap >> j & 1:
                u = up[u][j]
        if u == v:
            return u
        for j in reversed(range(height)):
            if up[u][j] != up[v][j]:
                u, v = up[u][j], up[v][j]
        return up[u][0]

    for x in range(1, n):
        p = parents[x][0]
        for y in parents[x][1:]:
            p = meet(p, y)
        tree[p].append(x)
        depth[x] = depth[p] + 1
        up[x][0] = p
        for j in range(1, height):
            up[x][j] = up[up[x][j - 1]][j - 1]
    return tree


def tree_and_counts(graph):
    parents = [[] for _ in graph["labels"]]
    for v, cs in enumerate(graph["children"]):
        for w in cs:
            parents[w].append(v)
    return dominator_tree(parents), list(map(len, parents))


def strict_keys(tree, labels, rank):
    out = []
    for z in labels:
        out.append([0, 0, 0] if z is None else [1, rank[z], rank[z]**2])
    for v in reversed(range(len(tree))):
        for c in tree[v]:
            for k in range(3):
                out[v][k] += out[c][k]
    return list(map(tuple, out))


def trip_keys(a, b, width=None):
    x, y = keys(a, b, width)
    first, cx = tree_and_counts(a)
    second, cy = tree_and_counts(b)
    rank = {}
    stack = [0]
    while stack:
        v = stack.pop()
        if a["labels"][v] is not None:
            rank[a["labels"][v]] = len(rank)
        stack.extend(first[v])
    if set(rank) != set(b["labels"]) - {None}:
        raise ValueError("The networks must have identical leaf sets")

    def join(rows, tree, labels, side):
        strict = strict_keys(tree, labels, rank)
        return [(side,) if k is None else (k, m) for k, m in zip(rows, strict)]

    return (join(x, first, a["labels"], 0), cx), (join(y, second, b["labels"], 1), cy)


def tripartition(a, b, allow_root=False, width=None):
    (x, cx), (y, cy) = trip_keys(a, b, width)

    def missed(u, c, v, d):
        if not sum(c):
            raise ValueError("The normalized distance requires nonempty arc sets")
        valid = {k for k, count in zip(v, d) if allow_root or count}
        return Fraction(sum(count for k, count in zip(u, c) if k not in valid), sum(c))

    return (missed(x, cx, y, cy) + missed(y, cy, x, cx)) / 2
