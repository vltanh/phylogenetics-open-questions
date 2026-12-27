"""Encode graph coloring with LCA constraints and construct a network from a coloring."""

from anchored import anchored_network, pair


def vertex_row(x):
    return "vertex:" + x


def graph(vertices, edges):
    adjacency = {x: set() for x in vertices}
    if len(adjacency) != len(vertices) or any(not isinstance(x, str) for x in vertices):
        raise ValueError("use distinct string names for vertices")
    for x, y in edges:
        if x not in adjacency or y not in adjacency or x == y:
            raise ValueError("use loopless edges between named vertices")
        adjacency[x].add(y)
        adjacency[y].add(x)
    return adjacency


def partial_instance(rows, required, excluded):
    """Emit Demands with positive and negative memberships specified independently."""
    if required.keys() != excluded.keys():
        raise ValueError("give both fields for each data label, using [] for no conditions")
    rows = set(rows)
    if not required and not rows:
        raise ValueError("at least one label is required")
    anchors = {i: (("anchor", i, "a"), ("anchor", i, "b")) for i in rows}
    labels = {i: pair(*ab) for i, ab in anchors.items()}
    leaves = {("leaf", x) for x in required}
    relation = set()
    for i, ab in anchors.items():
        for x in ab:
            leaves.add(x)
            relation.add(((x,), labels[i]))
        for j in rows - {i}:
            for y in anchors[j]:
                relation.add((labels[i], pair(ab[0], y)))
    for x in required:
        if not set(required[x]) | set(excluded[x]) <= rows:
            raise ValueError("unknown row")
        leaf = ("leaf", x)
        for i in required[x]:
            relation.add(((leaf,), labels[i]))
        for i in excluded[x]:
            relation.add((labels[i], pair(anchors[i][0], leaf)))
    return {"leaves": sorted(leaves), "strict_lca_relation": sorted(relation)}


def encode_graph(vertices, edges):
    """Polynomial reduction. No coloring or search is needed to emit the input."""
    adjacency = graph(vertices, edges)
    rows = ["left", "right", *(vertex_row(x) for x in vertices)]
    required = {x: {"left", "right", vertex_row(x)} for x in vertices}
    excluded = {x: {vertex_row(y) for y in adjacency[x]} for x in vertices}
    out = partial_instance(rows, required, excluded)

    def key(i):
        return pair(("anchor", i, "a"), ("anchor", i, "b"))

    out["incomparable_lca_relation"] = [(key("left"), key("right"))]
    return out


def coloring_network(vertices, edges, coloring):
    """Given a proper coloring, realize the raw instance at its used-color cost."""
    adjacency = graph(vertices, edges)
    if set(coloring) != set(adjacency) or any(
            coloring[x] == coloring[y] for x in adjacency for y in adjacency[x]):
        raise ValueError("a proper coloring of every vertex is required")
    parents = {row: None for row in ["left", "right", *(vertex_row(x) for x in vertices)]}
    members = {x: {"left", "right"} | {vertex_row(y) for y in vertices
                                     if coloring[x] == coloring[y]} for x in vertices}
    network = anchored_network(parents, members)
    network.update(encode_graph(vertices, edges))
    network["coloring"] = coloring
    network["hybrid_vertices"] = network.pop("minimum_hybrid_vertices")
    network["maximum_block_hybrids"] = network.pop("minimum_maximum_block_hybrids")
    return network


def minimum_coloring(vertices, edges):
    """Find a minimum coloring by exponential search."""
    adjacency = graph(vertices, edges)
    order = sorted(vertices, key=lambda x: (-len(adjacency[x]), x))
    best = dict(zip(order, range(len(order))))
    current = {}

    def search(used):
        nonlocal best
        if used >= len(set(best.values())):
            return
        if len(current) == len(order):
            best = current.copy()
            return
        x = order[len(current)]
        forbidden = {current[y] for y in adjacency[x] if y in current}
        for color in range(used + 1):
            if color in forbidden:
                continue
            current[x] = color
            search(max(used, color + 1))
            del current[x]

    search(0)
    return best


def optimize_graph(vertices, edges):
    """Construct a witness with the minimum number of used colors."""
    best = minimum_coloring(vertices, edges)
    result = coloring_network(vertices, edges, best)
    result["chromatic_number"] = len(set(best.values()))
    return result
