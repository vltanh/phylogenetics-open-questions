"""Enumerate small binary networks by incidence, with explicit isomorphism tests."""

from collections import Counter
from itertools import permutations, product


def graph_classes(o, d):
    """Fix ordinary taxa 0 to o-1 and reticulation taxa o to o+d-1."""
    # Vertex 0 is the stem child. The remaining internal vertices are numbered
    # in a topological order. Leaf and reticulation children have fixed names.
    t = o + 2 * d - 1
    assert o >= 1 and d >= 0
    vertices = tuple(range(t))
    if not vertices:
        return {()}
    orders = tuple((0,) + p for p in permutations(vertices[1:]))
    classes = set()
    labels = tuple(range(o, o + d))
    retics = set(permutations(labels + labels))

    def comparable(v, w, internal):
        while v > w:
            v = internal[v - 1]
        return v == w

    for internal in product(*(range(v) for v in vertices[1:])):
        for leaves in product(vertices, repeat=o):
            degrees = Counter(internal + leaves)
            if any(degrees[v] not in (1, 2) for v in vertices):
                continue
            slots = [v for v in vertices if degrees[v] == 1]
            assert len(slots) == 2 * d
            for pattern in retics:
                taxon = dict(zip(slots, pattern, strict=True))
                parents = [[v for v in slots if taxon[v] == x] for x in labels]
                if any(comparable(b, a, internal) for a, b in parents):
                    continue
                # Rename every internal vertex except the stem child. The arc
                # sets retain the taxon names on the other end of each edge.
                def edges(rename):
                    tree = tuple(sorted((rename[u], rename[v]) for v, u in enumerate(internal, 1)))
                    tips = tuple(rename[u] for u in leaves)
                    hybrids = tuple(tuple(sorted((rename[a], rename[b]))) for a, b in parents)
                    return tree, tips, hybrids

                classes.add(min(map(edges, orders)))
    return classes
