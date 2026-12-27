"""Parity examples and explicit bit-flip restriction isomorphisms."""

from itertools import product

from gall_coverage import induced, predecessors


def parity_network(n, parity):
    adj = {("leaf", i): set() for i in range(n)}

    def edge(a, b):
        adj.setdefault(a, set()).add(b)
        adj.setdefault(b, set())

    for i in range(n):
        edge(("column", i, ()), ("leaf", i))
    for bits in product((0, 1), repeat=n):
        if sum(bits) % 2 != parity or not any(bits):
            continue
        for d in range(n-1):
            edge(("tree", bits[:d]), ("tree", bits[:d+1]))
        last = ("tree", bits[:-1])
        for i in range(n):
            if bits[i]:
                row = ("row", i, bits)
                edge(last, row)
                last = row
                edge(row, ("column", i, bits[:-1]))
                for d in range(n-1):
                    edge(("column", i, bits[:d+1]), ("column", i, bits[:d]))
    return induced(("tree", ()), adj, range(n))


def flip(vertex, j):
    if vertex[0] == "leaf":
        return vertex
    bits = vertex[-1]
    if len(bits) <= j:
        return vertex
    return (*vertex[:-1], bits[:j]+(1-bits[j],)+bits[j+1:])


def universal_vertices(net, n):
    reachable = {}

    def leaves(u):
        if u not in reachable:
            reachable[u] = set().union(*(leaves(v) for v in net[u])) if net[u] else {u}
        return reachable[u]

    return sum(len(leaves(u)) == n for u in net)


def check_parity(stats):
    for n in range(4, 9):
        pair = [parity_network(n, p) for p in range(2)]
        counts = set()
        for root, graph in pair:
            indeg = predecessors(graph)
            assert root == ("tree", ())
            assert all((len(indeg[u]), len(out)) in ((1, 2), (2, 1), (1, 0))
                       for u, out in graph.items() if u != root)
            assert sum(len(p) == 2 for p in indeg.values()) == n*(2**(n-2) - 1)
            counts.add(universal_vertices(graph, n))
        assert counts == {n-1, n}
        for j in range(n):
            (r, a), (s, b) = [induced(*net, set(range(n)) - {j}) for net in pair]
            assert flip(r, j) == s
            assert {flip(u, j): {flip(v, j) for v in ch} for u, ch in a.items()} == b
            stats["parity_deletion_isomorphisms"] += 1
