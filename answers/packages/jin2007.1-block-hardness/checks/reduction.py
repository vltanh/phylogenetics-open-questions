"""The binary fixed-tree instance and a common switching for any cut."""

from one_transfer import indexed_tree


def taxa(i, b):
    x = 6*i + 3*b + 1
    return x, x+1, x+2


def bud(i, b):
    x, g, h = taxa(i, b)
    return ((x, g), h)


def species(n):
    tree = 0
    for i in range(n):
        tree = ((bud(i, 0), bud(i, 1)), tree)
    return tree


def force(n, i):
    c = [0] * (6*n+1)
    for b in (0, 1):
        c[taxa(i, b)[0]] = 1
    return tuple(c)


def test(n, edge, p):
    c = [0] * (6*n+1)
    for i in range(n):
        for b in (0, 1):
            x, g, h = taxa(i, b)
            c[x] = 1
            c[h] = int((i, b) in ((edge[0], p), (edge[1], 1-p)))
            c[g] = 1-c[h]
    return tuple(c)


def encode(n, edges, threshold, distinct=False):
    """Return species tree, alignment, transfer budget and parsimony threshold."""
    if (not isinstance(n, int) or n < 1 or not 0 <= threshold <= len(edges)
            or any(not (0 <= i < n and 0 <= j < n) for i, j in edges)):
        raise ValueError("Use a nonempty vertex set and an in-range cut threshold.")
    margin = len(edges) * (4*n+2)
    weight = margin+1
    columns = []
    for i in range(n):
        columns.extend([force(n, i)] * weight)
    for edge in edges:
        columns.extend(test(n, edge, b) for b in (0, 1))
    target = n*weight + margin - threshold
    if distinct:
        columns.extend(tuple(int(i == j) for i in range(6*n+1)) for j in range(6*n+1))
        target += 6*n+1
    return species(n), tuple(columns), n, target


def certificate(cut):
    """Place donors on the unselected main tips and recipients on selected tips."""
    arcs, _, _ = indexed_tree(species(len(cut)))
    by_child = {v: (u, v) for u, v in arcs}
    return tuple((by_child[taxa(i, b)[0]], (2*i + int(cut[i] == b),))
                 for i in range(len(cut)) for b in (0, 1))
