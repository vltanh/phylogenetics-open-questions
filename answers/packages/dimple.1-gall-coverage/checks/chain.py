"""Simple binary networks requiring a simultaneous observation of all labels."""

from collections import deque
from itertools import combinations

from gall_coverage import induced, predecessors


def chain(r, side):
    """A level 3r+3 example on r+4 labels, with the first leaf on the chosen side."""
    if r < 0 or side not in (0, 1):
        raise ValueError("Use a nonnegative number of stages and a binary side.")
    graph = {("leaf", j): set() for j in range(r+4)}
    for j in range(1, r+4):
        graph["tip", j] = {("leaf", j)}
    graph["root",] = {("entry",), ("row", 0, 1-side)}
    graph["entry",] = {("leaf", 0), ("row", 0, side)}
    for i in range(r):
        for a in range(2):
            graph["row", i, a] = {("gate", i, a), ("wire", i, 1-a)}
            graph["gate", i, a] = {("tip", i+1), ("wire", i, a)}
            graph["wire", i, a] = {("row", i+1, a)}
    for a in range(2):
        graph["row", r, a] = {("tip", r+1+2*a), ("fork", a)}
        graph["fork", a] = {("tip", r+3-2*a), ("tip", r+2)}
    return ("root",), graph


def longest(graph, start, end):
    lengths = {end: 0}
    def length(x):
        if x not in lengths:
            lengths[x] = 1 + max((length(y) for y in graph[x]), default=float("-inf"))
        return lengths[x]
    return length(start)


def bridgeless(graph):
    core = {u for u in graph if graph[u]}
    incoming = predecessors(graph)
    for a in core:
        for b in graph[a] & core:
            seen = {a}
            todo = deque(seen)
            while todo:
                x = todo.popleft()
                for y in ((incoming[x] | graph[x]) & core) - seen:
                    if (x, y) != (a, b):
                        seen.add(y)
                        todo.append(y)
            assert b in seen


def renaming(r, deleted, u):
    kind = u[0]
    if kind == "row" or kind == "gate":
        return (*u[:-1], u[-1] ^ int(u[1] < deleted))
    if kind == "wire":
        return (*u[:-1], u[-1] ^ int(u[1]+1 < deleted))
    return u


def canonical_tip_names(r, digraph):
    root, graph = digraph
    def name(x):
        if x[0] == "fork":
            return ("row", r, x[1])
        return x
    result = {name(u): {name(v) for v in ch} for u, ch in graph.items()}
    assert len(result) == len(graph)
    return name(root), result


def check_chains(stats, isomorphic):
    for r in [*range(8), 12, 18, 27]:
        labels = set(range(r+4))
        pair = [chain(r, a) for a in range(2)]
        for a, (root, graph) in enumerate(pair):
            assert induced(root, graph, labels) == (root, graph)
            prev = predecessors(graph)
            assert all((len(prev[u]), len(ch)) in ((1, 2), (2, 1), (1, 0))
                       for u, ch in graph.items() if u != root)
            assert len(graph[root]) == 2 and not prev[root]
            assert sum(len(ps) == 2 for ps in prev.values()) == 3*r+3
            bridgeless(graph)
            assert longest(graph, ("entry",), ("leaf", r+1)) == 3*r+3+a
        for j in labels:
            parts = [induced(*net, labels - {j}) for net in pair]
            if j > r:
                parts = [canonical_tip_names(r, graph) for graph in parts]
            (u, g), (v, h) = parts
            def move(x):
                return renaming(r, j, x)
            assert move(u) == v
            assert {move(x): {move(y) for y in children} for x, children in g.items()} == h
            stats["chain_deletion_isomorphisms"] += 1
        if r <= 1:
            assert not isomorphic(*pair)
            for d in range(1, len(labels)):
                for subset in combinations(labels, d):
                    assert isomorphic(*(induced(*net, subset) for net in pair))
