"""Child-indexed rooted tree growth and local realization of coordinate changes."""

from itertools import product

from local_walk import ROOT, TREE, neighborhoods
from source_walk import TAIL, horizontal


def words(n):
    return product(*(range(1, 2*j - 2) for j in range(2, n+1)))


def grow(word):
    """Vertex 1 is the first leaf. Split 2*j-2 and leaf 2*j-1 arrive together."""
    kinds = [ROOT, (3, 0)]
    arcs = [(0, 1)]
    for j, child in enumerate(word, 2):
        parent = next(p for p, c in arcs if c == child)
        arcs.remove((parent, child))
        t = len(kinds)
        kinds.extend([TREE, (3, j-1)])
        arcs.extend([(parent, t), (t, child), (t, t + 1)])
    return tuple(kinds), tuple(arcs)


def tree_edits(kinds, arcs, j, c, d):
    """Changing the growth coordinate for leaf j from child c to child d."""
    t = 2*j - 2
    parents, children = neighborhoods(kinds, arcs)

    def tube(v):
        while parents[v][0] > t:
            v = parents[v][0]
        return v

    def move(child, host_child):
        nonlocal arcs, parents
        target = (parents[host_child][0], host_child)
        arcs = horizontal(kinds, arcs, TAIL, (t, child), target)
        if arcs is None:
            raise ValueError((j, c, d, t, child, target))
        parents, _ = neighborhoods(kinds, arcs)
        return arcs

    C, D, X, M = map(tube, (c, d, t + 1, t))
    assert set(children[t]) == {C, X}
    if M != t:
        yield move(C, M)
    yield move(X if M == t else M, D)
    if M != t:
        yield move(D, X)


def unrotate(kinds, arcs, v):
    """Read the inserted leaf and reverse the rotation using only a marked split."""
    parents, children = neighborhoods(kinds, arcs)

    def minimum(a):
        if not children[a]:
            return kinds[a][1] + 1
        return min(minimum(z) for z in children[a])

    j = minimum(v)
    x, = (z for z in children[v] if minimum(z) == j)
    u = v
    while minimum(parents[u][0]) == j:
        u = parents[u][0]
    t = parents[u][0]
    c, = (z for z in children[t] if z != u)
    assert minimum(c) < j
    return j, horizontal(kinds, arcs, TAIL, (t, c), (v, x))


def check_rotations(n):
    """Enumerate the intermediate trees used by the coordinate comparison."""
    from collections import Counter
    from local_walk import canonical

    counts = Counter()
    for word in words(n):
        kinds, arcs = grow(word)
        parents, _ = neighborhoods(kinds, arcs)
        for j, c in enumerate(word, 2):
            t = 2*j - 2
            v = parents[t][0]
            if v < t:
                continue
            # Choose any different destination for the middle edit.
            if j == 2:
                continue
            d = 2 if c == 1 else 1
            rotated = next(tree_edits(kinds, arcs, j, c, d))
            i, recovered = unrotate(kinds, rotated, v)
            assert i == j and set(recovered) == set(arcs)
            counts[canonical(kinds, rotated)] += 1
    assert max(counts.values(), default=0) <= n-1
    return {"rotations": counts.total(), "maximum_load": max(counts.values(), default=0)}
