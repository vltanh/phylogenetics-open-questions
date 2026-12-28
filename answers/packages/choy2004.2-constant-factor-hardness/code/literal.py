"""Unsubdivided agreement from an undirected graph with vertex set range(n)."""

from itertools import product

from networks import Graph


def switch(n, edges):
    if n < 1:
        raise ValueError("Expected at least one vertex")
    adjacent = set()
    for x, y in edges:
        if x == y or x not in range(n) or y not in range(n):
            raise ValueError("Expected edges of a loopless graph")
        adjacent.update(((x, y), (y, x)))
    clones = list(product(range(n), range(2), range(2)))
    index = {a: i for i, a in enumerate(clones)}

    def wire(i, k):
        x, a, b = clones[i]
        y, c, d = clones[k]
        return (index[y, c, b if (x, y) in adjacent or a != c else 1-b], index[x, a, d])

    return clones, wire


def frame(n, selected, direct=True):
    """The backbone with marker n and optional arms for labels below n."""
    graph = Graph()
    graph.root = ("split", 0)
    end = graph.leaf(n)
    for i in range(n):
        here = ("split", i)
        below = ("split", i+1) if i+1 < n else end
        for b in range(2):
            fork = ("fork", i, b)
            graph.arc(here, fork)
            for c in range(2):
                graph.arc(fork, ("tap", i, c))
            graph.arc(("tap", i, b), below)
        if i in selected:
            graph.arc(("tap", i, 0), graph.leaf(i) if direct else ("first", i))
    if direct:
        graph.validate()
    return graph


def tower(n, wire):
    graph = frame(n, range(n), direct=False)
    depth = 6*n+1
    for i in range(n):
        leaf = graph.leaf(i)
        graph.arc(("first", i), ("step", i, 0))
        graph.arc(("first", i), ("join", i, 0))
        for r in range(depth+1):
            graph.arc(("step", i, r), ("join", i, r))
            graph.arc(("step", i, r), ("step", i, r+1) if r < depth else leaf)
            graph.arc(("join", i, r), ("join", i, r+1) if r < depth else ("fan", i, 0))
        for k in range(n):
            graph.arc(("fan", i, k), ("receive", *wire(i, k)))
            graph.arc(("fan", i, k), ("fan", i, k+1) if k+1 < n
                      else ("receive", wire(i, i)[0], 0))
            graph.arc(("receive", i, k), ("receive", i, k+1) if k+1 < n else ("start", i))
        for b in range(2):
            graph.arc(("start", i), ("rung", i, 0, b))
            for r in range(depth):
                for c in range(2):
                    graph.arc(("rung", i, r, b), ("rung", i, r+1, c))
            graph.arc(("rung", i, depth, b), ("last", i))
        graph.arc(("last", i), leaf)
    graph.validate()
    assert len(graph.children) == 26*n*n+17*n+1
    return graph


def reduction(n, edges):
    clones, wire = switch(n, edges)
    size = len(clones)
    relation = {(i, wire(i, j)[0]) for i, j in product(range(size), repeat=2)}
    left = frame(size, range(size))
    right = tower(size, wire)
    return left, right, clones, relation
