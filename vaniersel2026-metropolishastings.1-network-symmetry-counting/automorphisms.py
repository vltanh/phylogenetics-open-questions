"""Count leaf-fixing automorphisms of a simple planted binary network."""

from collections import deque
from dataclasses import dataclass
from itertools import product

import networkx as nx


@dataclass(frozen=True)
class BlobCount:
    size: int
    tied_pairs: int
    automorphisms: int

    @property
    def orders_tested(self):
        return 2**self.tied_pairs


def validate(graph, labels):
    """Check Definition 7 of van Iersel et al.; return a topological ordering."""
    if not graph.is_directed() or graph.is_multigraph():
        raise ValueError("expected a simple directed graph")
    try:
        vertices = list(nx.topological_sort(graph))
    except nx.NetworkXUnfeasible as exc:
        raise ValueError("the input contains a directed cycle") from exc
    degrees = [(graph.in_degree(v), graph.out_degree(v)) for v in vertices]
    if degrees.count((0, 1)) != 1 or not set(degrees) <= {(0, 1), (1, 0), (1, 2), (2, 1)}:
        raise ValueError("expected one planted root and binary tree, reticulation and leaf vertices")
    leaves = {v for v in vertices if graph.out_degree(v) == 0}
    if leaves != set(labels) or len(set(labels.values())) != len(leaves):
        raise ValueError("each leaf must have a different taxon label")
    return vertices


def mu_vectors(graph, order):
    leaves = [v for v in order if graph.out_degree(v) == 0]
    dimension = len(leaves)
    index = {v: i for i, v in enumerate(leaves)}
    result = {}
    for v in reversed(order):
        children = list(graph[v])
        if len(children) == 0:
            result[v] = tuple(int(i == index[v]) for i in range(dimension))
        elif len(children) == 1:
            result[v] = result[children[0]]
        else:
            result[v] = tuple(a + b for a, b in zip(result[children[0]], result[children[1]]))
    return result


def ordered_code(sinks, parents, colors, flips):
    """Number vertices in their first encounter from sinks along ordered parents."""
    queue = deque(sinks)
    indices = {v: i for i, v in enumerate(sinks)}
    code = []
    while queue:
        v = queue.popleft()
        ordered = parents[v]
        if v in flips:
            ordered = reversed(ordered)
        incoming = []
        for parent in ordered:
            if parent not in indices:
                indices[parent] = len(indices)
                queue.append(parent)
            incoming.append(indices[parent])
        code.append((colors[v], tuple(incoming)))
    return code


def count_blob(blob, graph, pins, position, mu):
    vertices = list(blob)
    # Each port is already fixed. Only pinned names may enter a vertex color.
    # Intern colors before ordering unequal parents to keep comparisons local.
    palette = {}
    colors = {}
    for v in vertices:
        key = (position[v] if v in pins else None, graph.in_degree(v), graph.out_degree(v),
               mu[v] if mu is not None else None)
        colors[v] = palette.setdefault(key, len(palette))
    sinks = [v for v in vertices if blob.out_degree(v) == 0]
    assert all(v in pins for v in sinks)
    parents = {v: sorted(blob.predecessors(v), key=colors.__getitem__) for v in vertices}
    tied = [v for v, pair in parents.items() if len(pair) == 2 and colors[pair[0]] == colors[pair[1]]]
    reference = ordered_code(sinks, parents, colors, set())
    matches = 1  # the all-zero choice
    choices = product((False, True), repeat=len(tied))
    next(choices)
    for mask in choices:
        flips = {v for v, bit in zip(tied, mask) if bit}
        if ordered_code(sinks, parents, colors, flips) == reference:
            matches += 1
    return BlobCount(len(vertices), len(tied), matches)


def count_automorphisms(graph, labels, *, with_mu=False):
    """Return (group order, non-singleton blob statistics).

    The graph may use arbitrary hashable vertices. A label mapping must identify
    exactly the sinks. Node attributes and edge attributes are ignored.
    """
    order = validate(graph, labels)
    position = {v: i for i, v in enumerate(order)}
    mu = mu_vectors(graph, order) if with_mu else None
    underlying = graph.to_undirected()
    bridges = list(nx.bridges(underlying))
    pins = set(labels) | {order[0]} | {v for bridge in bridges for v in bridge}
    underlying.remove_edges_from(bridges)
    results = []
    exponent = 0
    for nodes in nx.connected_components(underlying):
        if len(nodes) == 1:
            continue
        local = count_blob(graph.subgraph(nodes), graph, pins, position, mu)
        results.append(local)
        exponent += local.automorphisms.bit_length() - 1
        assert local.automorphisms == 1 << (local.automorphisms.bit_length() - 1)
    return 1 << exponent, results


def main():
    import argparse
    import json

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("network", help="JSON with arcs and a list of [leaf, taxon] pairs")
    parser.add_argument("--mu", action="store_true", help="also color vertices by path counts")
    parser.add_argument("--support", action="store_true",
                        help="use embedded support trees when present; use blobs otherwise")
    args = parser.parse_args()
    with open(args.network, encoding="utf-8") as stream:
        data = json.load(stream)
    graph = nx.DiGraph()
    arcs = [tuple(edge) for edge in data["arcs"]]
    if len(arcs) != len(set(arcs)):
        parser.error("repeated directed arc")
    graph.add_edges_from(arcs)
    leaves = dict(data["leaves"])
    if len(leaves) != len(data["leaves"]):
        parser.error("repeated leaf")
    count = None
    if args.support:
        from support import count_via_support, odd_support_count
        validate(graph, leaves)
        if odd_support_count(graph):
            count = 1
        else:
            _, count = count_via_support(graph, leaves)
    if count is None:
        count, _ = count_automorphisms(graph, leaves, with_mu=args.mu)
    print(count)


if __name__ == "__main__":
    main()
