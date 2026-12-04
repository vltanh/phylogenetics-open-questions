"""Construct a binary support network with width two and prescribed base level."""


def skeleton(m):
    if m < 3:
        raise ValueError("the ladder must have at least three columns")
    a = [f"a{i}" for i in range(m)]
    b = [f"b{i}" for i in range(m)]
    arcs = set(zip(a, a[1:])) | set(zip(b, b[1:])) | set(zip(a, b))
    arcs.add((b[-1], "terminal"))
    order = [v for pair in zip(a, b) for v in pair] + ["terminal"]
    bags = []
    for i in range(m - 1):
        bags.extend(({a[i], b[i], a[i+1]}, {b[i], a[i+1], b[i+1]}))
    bags.append({b[-1], "terminal"})
    ends = [(i, i+1) for i in range(len(bags)-1)]
    for vertex in (b[0], a[-1]):
        incoming, = [(u, v) for u, v in arcs if v == vertex]
        outgoing, = [(u, v) for u, v in arcs if u == vertex]
        arcs.difference_update((incoming, outgoing))
        neighbor = incoming[0]
        arcs.add((neighbor, outgoing[1]))
        bags = [bag if vertex not in bag else ((bag - {vertex}) | {neighbor})
                for bag in bags]
        order.remove(vertex)
    return tuple(order), arcs, bags, ends


def construct(m):
    """Return the input arcs, topology order, decomposition, and optimal support."""
    order, original, bags, links = skeleton(m)
    arcs, optimal, topo, optional_pairs = set(), set(), [], []
    outgoing = {v: [] for v in order}
    for i, (u, v) in enumerate(sorted(original)):
        p, q, r, leaf = (f"{mark}_{i}" for mark in ("p", "q", "r", "leaf"))
        forced = {(u, p), (p, q), (r, v), (q, leaf)}
        optional_pairs.append(((p, r), (q, r)))
        arcs.update(forced | {(p, r), (q, r)})
        optimal.update(forced | {(p, r)})
        outgoing[u].extend((p, q, leaf, r))
        parent = next(k for k, bag in enumerate(bags) if {u, v} <= bag)
        j = len(bags)
        bags.extend(({u, v, p}, {p, v, r}, {p, r, q}, {q, leaf}))
        links.extend(((parent, j), (j, j+1), (j+1, j+2), (j+2, j+3)))
    for v in order:
        topo.append(v)
        topo.extend(outgoing[v])
    return arcs, tuple(topo), tuple(map(frozenset, bags)), tuple(links), optimal, tuple(optional_pairs)
