"""Reduction from 3-SAT through a partition into acyclic induced digraphs."""

from codisplay import topological


def circuit(n, clauses):
    """Use signed literals on variables 1 through n. Hub 0 denotes false."""
    if n < 0:
        raise ValueError('negative variable count')
    arcs = set()

    def tie(i, j):
        arcs.update([(i, j), (j, i)])

    m = 2*(n+1)
    for i in range(0, m, 2):
        tie(i, i+1)
    for clause in clauses:
        if len(clause) != 3 or any(not 1 <= abs(v) <= n for v in clause):
            raise ValueError('expected three signed variable indices')
        for j, v in enumerate((0, *clause)):
            tie(m+j, 2*abs(v) + (v >= 0))
            arcs.add((m+j, m+(j+1) % 4))
        m += 4
    return m, arcs


def comb(end, sides):
    for t in reversed(sides):
        end = (end, t)
    return end


def pair(i):
    return 2+2*i, 3+2*i


def profile(n, edges):
    """Each active index contributes its pair to the side ending at taxon 0."""
    if n <= 0:
        raise ValueError('empty digraph')
    pairs = [pair(i) for i in range(4*n)]

    def tree(active, sides):
        return comb(0, sides), comb(1, [p for k, p in enumerate(pairs) if k not in active])

    yield tree(set(), [])
    for i, p in enumerate(pairs):
        yield tree({i}, [p])
        yield tree({i}, p)
    for u, v in sorted(set(edges)):
        if u == v or not 0 <= u < n or not 0 <= v < n:
            raise ValueError('expected loopless digraph')
        for offset in range(0, 4*n, n):
            i, j = u+offset, v+offset
            a, b = pairs[i]
            yield tree({i, j}, [a, pairs[j], b])


def witness(n, edges, red):
    """Build an ordered path diagram from an acyclic red and blue partition."""
    edges = set(edges)
    red = set(red)
    blue = set(range(n)) - red

    def order(nodes):
        result = topological(nodes, [(u, v) for u, v in edges if u in nodes and v in nodes])
        if result is None:
            raise ValueError('monochromatic cycle')
        return result[0]

    left = sorted(blue) + order(red)
    right = order(blue)[::-1] + sorted(red)
    paths = {0: [1, 1], 1: []}
    for order_list, pos in [(left, 0), (right, 1)]:
        for offset in range(0, 4*n, n):
            paths[0].extend(pair(i+offset)[pos] for i in order_list)
    for i in range(4*n):
        first, other = pair(i)[::1 if i % n in red else -1]
        paths[1].append(first)
        paths[first] = [other]
        paths[other] = []
    return paths
