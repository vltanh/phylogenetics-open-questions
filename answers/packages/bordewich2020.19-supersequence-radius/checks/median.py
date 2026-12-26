"""A reduction from undirected Clique to unit edit-distance Median String."""
from itertools import combinations


def instance(vertices, edges, k):
    """Return the words, cost threshold, and vote multiplicity."""
    vertices = tuple(dict.fromkeys(vertices))
    if not vertices or k < 2:
        raise ValueError('require a nonempty graph and k at least two')
    m = k + 1
    arcs = set()
    for u, v in edges:
        if u not in vertices or v not in vertices or u == v:
            raise ValueError('invalid edge')
        arcs.update(((u, v), (v, u)))
    links = [(i, j, u, v) for i, j in combinations(range(k), 2) for u, v in arcs]
    b = m*(len(links)+1) + 1
    n = (m+1)*(b+len(links)+1) + 1
    rows = []

    def emit(labels):
        w = [('private', len(rows))] * m
        for index, code in labels:
            w[index] = code
        rows.append(tuple(w))

    for i in range(m):
        for v in vertices:
            for _ in range(b):
                emit([(i, (i, v))])
    for i, j, u, v in links:
        emit([(i+1, (i, u)), (j+1, (j, v))])
    for _ in range(n):
        emit([])
    return rows, m*len(rows) - m*b - k*(k-1)//2, b
