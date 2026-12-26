"""Construct the tree-child counting instance and decode the oracle's answer."""

from argparse import ArgumentParser
from dataclasses import dataclass
from itertools import product
import json


@dataclass
class Network:
    root: int
    arcs: list
    labels: dict
    local_parents: list
    connector_parents: list
    connector_branches: list
    anchors: list
    local_tips: list
    connector_tips: list

    @property
    def order(self):
        return 1 + max(max(arc) for arc in self.arcs)


def construct(m, edges, k=None):
    """Build the explicit DAG N(G,K), with integer vertex and leaf identifiers."""
    if m < 1:
        raise ValueError("The empty graph has independent-set count one without an oracle")
    edges = sorted(tuple(sorted(edge)) for edge in edges)
    if len(set(edges)) != len(edges) or any(not 0 <= v < w < m for v, w in edges):
        raise ValueError("Edges must specify a simple graph on range(m)")
    incident = [[] for _ in range(m)]
    for index, (v, w) in enumerate(edges):
        incident[v].append(index)
        incident[w].append(index)
    if k is None:
        k = m + 2
    if k < max(2, 1 + max(map(len, incident))):
        raise ValueError("K must be at least two and exceed the maximum degree")

    branches = list(edges)
    for v, slots in enumerate(incident):
        while len(slots) < k - 1:
            slots.append(len(branches))
            branches.append((v, m + len(branches) - len(edges)))

    arcs, labels = [], {}
    next_vertex = 0

    def vertex():
        nonlocal next_vertex
        result = next_vertex
        next_vertex += 1
        return result

    def leaf(parent):
        tip = vertex()
        labels[tip] = len(labels)
        arcs.append((parent, tip))
        return tip

    def reticulation(parents):
        retic = vertex()
        arcs.extend((parent, retic) for parent in parents)
        return (retic, tuple(parents)), leaf(retic)

    roots, anchors, locals_, local_tips = [], [], [], []
    connector_at = {}
    for v, slots in enumerate(incident):
        a = vertex()
        roots.append(a)
        previous = a
        for index in slots:
            current = vertex()
            arcs.append((previous, current))
            connector_at[index, v] = current
            previous = current
        b = vertex()
        arcs.append((previous, b))
        anchors.append(leaf(b))
        local, tip = reticulation((a, b))
        locals_.append(local)
        local_tips.append(tip)
    for index in range(len(edges), len(branches)):
        _, side = branches[index]
        side_root = vertex()
        roots.append(side_root)
        anchors.append(leaf(side_root))
        connector_at[index, side] = side_root
    connectors, connector_tips = [], []
    for index, (v, w) in enumerate(branches):
        connector, tip = reticulation((connector_at[index, v], connector_at[index, w]))
        connectors.append(connector)
        connector_tips.append(tip)

    # Resolve the scaffold as a caterpillar on the distinct branch roots.
    root = roots[-1]
    for branch_root in reversed(roots[:-1]):
        parent = vertex()
        arcs.extend(((parent, branch_root), (parent, root)))
        root = parent
    return Network(root, arcs, labels, locals_, connectors, branches, anchors,
                   local_tips, connector_tips)


def decode_coefficients(m, q, count, k=None):
    """Return a_0,...,a_m from D(N). All operations use exact integers."""
    if k is None:
        k = m + 2
    if k < m + 2 or m < 1 or q < 0 or not 0 < count <= 1 << (m + q):
        raise ValueError("Inputs do not meet the one-query construction's bounds")
    base = 1 << k
    value, remainder = divmod(count * base**m, 1 << (m + q))
    if remainder:
        raise ValueError("The reported count violates the scaling identity")
    coefficients = [0] * (m + 1)
    for j in range(m, -1, -1):
        digit = (value + base // 2) % base - base // 2
        coefficients[j] = digit if j % 2 == 0 else -digit
        value = (value - digit) // base
    if value or coefficients[0] != 1 or any(a < 0 for a in coefficients):
        raise ValueError("The reported count violates the coefficient bounds")
    return coefficients


def display_cluster_family(net, local_choices, connector_choices):
    """Canonically encode a switching by leaf clusters, ignoring unary vertices."""
    retics = net.local_parents + net.connector_parents
    retained = {retic: parents[bit]
                for (retic, parents), bit in zip(retics, local_choices + connector_choices,
                                                  strict=True)}
    children = [[] for _ in range(net.order)]
    for u, v in net.arcs:
        if v not in retained or u == retained[v]:
            children[u].append(v)
    stack = [net.root]
    preorder = []
    while stack:
        node = stack.pop()
        preorder.append(node)
        stack.extend(children[node])
    assert len(preorder) == len(set(preorder)) == net.order
    clusters = [0] * net.order
    for node in reversed(preorder):
        if node in net.labels:
            clusters[node] = 1 << net.labels[node]
        else:
            for child in children[node]:
                clusters[node] |= clusters[child]
    assert all(clusters)
    return frozenset(clusters)


def displayed_count_by_switchings(net):
    """Exponential verifier for small cases."""
    local_assignments = list(product(range(2), repeat=len(net.local_parents)))
    return len({display_cluster_family(net, local, connector)
                for connector in product(range(2), repeat=len(net.connector_parents))
                for local in local_assignments})


def main():
    parser = ArgumentParser(description=__doc__)
    modes = parser.add_subparsers(dest="mode", required=True)
    build = modes.add_parser("build")
    build.add_argument("vertices", type=int)
    build.add_argument("edges", help="JSON list of edge pairs")
    decode = modes.add_parser("decode")
    decode.add_argument("vertices", type=int)
    decode.add_argument("connectors", type=int)
    decode.add_argument("count", type=int)
    args = parser.parse_args()
    if args.mode == "build":
        net = construct(args.vertices, json.loads(args.edges))
        print(json.dumps({"root": net.root, "arcs": net.arcs, "labels": net.labels,
                          "connectors": len(net.connector_parents)}))
    else:
        coefficients = decode_coefficients(args.vertices, args.connectors, args.count)
        print(json.dumps({"coefficients": coefficients, "independent_sets": sum(coefficients)}))


if __name__ == "__main__":
    main()
