"""Parity witnesses checked on literal finite directed graphs."""

from collections import Counter
from itertools import product

from raw_decks import Graph, equivalent, literal_card

ROOT = ("r",)


def layered(extra, parity):
    """Construct arcs by enumerating subsets of the given parity."""
    n = len(extra)
    if n < 3 or any(type(v) is not int or v < 0 for v in extra) or not any(extra):
        raise ValueError("Use nonzero nonnegative extras on at least three taxa.")
    words = [w for w in range(1 << n) if w.bit_count() % 2 == parity]
    vertices = {ROOT: None}
    edges = Counter()

    def add(u, v):
        vertices.setdefault(u, None)
        vertices.setdefault(v, None)
        edges[u, v] += 1

    plural = sum(x > 0 for x in extra) >= 2
    for w in words:
        add(ROOT, ("w", w))
        for i in range(n):
            add(("w", w), ("p", i, (w >> i) & 1))
    for i, size in enumerate(extra):
        leaf = ("l", i)
        vertices[leaf] = i
        add(("p", i, 0), leaf)
        for j in range(size):
            joint = ("j", i, j)
            add(joint, leaf)
            for k in range(n):
                if not plural or k != i:
                    for b in (0, 1):
                        add(("p", k, b), joint)
    return Graph(vertices, edges)


def relabel(graph, omitted):
    def image(u):
        if u[0] == "w":
            return ("w", u[1] ^ (1 << omitted))
        if u[0] == "p" and u[1] == omitted:
            return ("p", u[1], 1 - u[2])
        return u

    names = {u: image(u) for u in graph.nodes}
    assert len(set(names.values())) == len(graph.nodes)
    return Graph(
        {names[v]: x for v, x in graph.nodes.items()},
        Counter({(names[u], names[v]): m for (u, v), m in graph.edges.items()}),
    )


def check_structure(graph, extra):
    outgoing = {v: set() for v in graph.nodes}
    incoming = {v: set() for v in graph.nodes}
    for (u, v), m in graph.edges.items():
        assert u != v and m == 1
        outgoing[u].add(v)
        incoming[v].add(u)
    starts = [v for v in graph.nodes if not incoming[v]]
    assert starts == [ROOT] and len(outgoing[ROOT]) >= 2
    assert {x for x in graph.nodes.values() if x is not None} == set(range(len(extra)))
    for v, label in graph.nodes.items():
        if label is None:
            assert outgoing[v] and (len(incoming[v]), len(outgoing[v])) != (1, 1)
        else:
            assert not outgoing[v] and len(incoming[v]) == 1 + extra[label]
    # Compute transitive reachability in reverse topological order.
    descendants = {}
    pending = set(graph.nodes)
    while pending:
        ready = {u for u in pending if outgoing[u].isdisjoint(pending)}
        assert ready
        for u in ready:
            descendants[u] = outgoing[u].union(*(descendants[v] for v in outgoing[u]))
        pending -= ready
    assert descendants[ROOT] == set(graph.nodes) - {ROOT}
    if sum(v > 0 for v in extra) >= 2:
        assert all(
            descendants[v].isdisjoint(outgoing[u])
            for u in graph.nodes
            for v in outgoing[u]
        )
    paths = {i: [] for i in range(len(extra))}
    for u in outgoing[ROOT]:
        for v in outgoing[u]:
            for leaf in outgoing[v]:
                if graph.nodes[leaf] is not None:
                    paths[graph.nodes[leaf]].append({u, v})
    for i, family in paths.items():
        for j in range(i):
            assert any(a.isdisjoint(b) for a in family for b in paths[j])
    # The same child of the root must reach every taxon in exactly two steps.
    return any(
        all(any(u in pair for pair in family) for family in paths.values())
        for u in outgoing[ROOT]
    )


def check_profile(extra):
    n = len(extra)
    g, h = (layered(extra, p) for p in range(2))
    assert check_structure(g, extra)
    assert not check_structure(h, extra)
    if n <= 4:
        assert not equivalent(g, h)
    restricted = {(0, 0): g, (1, 0): h}
    for mask in range(1, 1 << n):
        k = (mask & -mask).bit_length() - 1
        for p in (0, 1):
            prior = restricted[p, mask ^ (1 << k)]
            card = literal_card(prior, k)
            bare = prior.copy()
            bare.remove(("l", k))
            assert card == bare
            restricted[p, mask] = card
        left, right = restricted[0, mask], restricted[1, mask]
        for j in range(n):
            if (mask >> j) & 1:
                assert relabel(left, j) == right
        if n == 3:
            assert equivalent(left, right)


def main():
    for n, m in [(3, 3), (4, 2)]:
        for extra in product(range(m), repeat=n):
            if any(extra):
                check_profile(extra)
    for extra in [(3, 0, 2, 1), (0, 0, 0, 1, 0), (2, 0, 1, 0, 3), (1, 1, 1, 1, 1)]:
        check_profile(extra)
    print(
        "PASS prescribed leaf degrees, rooted DAGs, nonisomorphism and every proper restriction"
    )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use Python with assertions enabled.")
    main()
