"""Planarity classification and explicit drawings for graph-indexed galled networks."""

import argparse
import json
from itertools import pairwise

import networkx as nx


def source(data):
    n = data["n"]
    if type(n) is not int or any(
        len(edge) != 2 or any(type(i) is not int for i in edge)
        for edge in data["edges"]
    ):
        raise ValueError("integer vertex indices required")
    edges = [tuple(sorted(edge)) for edge in data["edges"]]
    if (
        n < 2
        or len(edges) != len(set(edges))
        or any(not 0 <= i < j < n for i, j in edges)
    ):
        raise ValueError("supply a simple graph on at least two indexed vertices")
    G = nx.Graph()
    G.add_nodes_from(range(n))
    G.add_edges_from(sorted(edges))
    return G


def cone(G):
    H = G.copy()
    s = max(G.nodes, default=-1) + 1
    H.add_edges_from((s, v) for v in G.nodes)
    return H, s


def outer_order(G):
    H, s = cone(G)
    success, certificate = nx.check_planarity(H)
    return list(certificate.neighbors_cw_order(s)) if success else None


def galled(G):
    n = len(G)
    E = sorted(G.edges)
    labels = []
    desc = {}
    arcs = []
    root = n
    new = n + 1
    times = {root: 0, **dict.fromkeys(G, 1)}
    private = {}
    for i in G:
        arcs.append((root, i))
        private[i] = []
        for j in range(1 + int(G.degree(i) == 0)):
            private[i].append(new)
            arcs.append((i, new))
            labels.append(new)
            times[new] = 2
            new += 1
    for u, v in E:
        r = new
        x = new + 1
        new += 2
        arcs.extend(((u, r), (v, r), (r, x)))
        labels.append(x)
        desc[(u, v)] = (r, x)
        times[r] = 1
        times[x] = 2
    return {"root": root, "arcs": arcs, "leaves": labels}, private, desc, times


def binary_galled(G):
    E = sorted(G.edges)
    n = len(G)
    order = {edge: i for i, edge in enumerate(E)}
    arcs = []
    labels = []
    times = {}
    new = 0

    def vertex(t):
        nonlocal new
        v = new
        new += 1
        times[v] = t
        return v

    incid = {}
    head = {}
    base = 2 * n + 2
    for i in G:
        ends = sorted((tuple(sorted((i, j))) for j in G[i]), key=order.get)
        if not ends:
            h = vertex(base)
            head[i] = h
            for _ in range(2):
                x = vertex(base + 1)
                arcs.append((h, x))
                labels.append(x)
            continue
        chain = [vertex(base + 2 * order[e]) for e in ends]
        head[i] = chain[0]
        arcs.extend(pairwise(chain))
        for u, e in zip(chain, ends):
            incid[i, e] = u
        x = vertex(times[chain[-1]] + 1)
        arcs.append((chain[-1], x))
        labels.append(x)

    # A binary host tree whose donor leaves are replaced by the donor chains.
    def backbone(group, level):
        if len(group) == 1:
            return head[group[0]]
        h = vertex(level)
        cut = len(group) // 2
        arcs.extend(
            (
                (h, backbone(group[:cut], level + 1)),
                (h, backbone(group[cut:], level + 1)),
            )
        )
        return h

    root = backbone(list(G), 0)
    for e in E:
        u, v = e
        r = vertex(base + 2 * order[e])
        x = vertex(times[r] + 1)
        arcs.extend(((incid[u, e], r), (incid[v, e], r), (r, x)))
        labels.append(x)
    return {"root": root, "arcs": arcs, "leaves": labels}, times


def padded(network):
    if len(set(network["leaves"])) != len(network["leaves"]):
        raise ValueError("repeated leaf")
    D = nx.DiGraph(network["arcs"])
    if len(network["arcs"]) != D.number_of_edges():
        raise ValueError("repeated arc")
    D.add_nodes_from([network["root"], *network["leaves"]])
    if not nx.is_directed_acyclic_graph(D) or [v for v in D if D.in_degree(v) == 0] != [
        network["root"]
    ]:
        raise ValueError("rooted acyclic input required")
    if set(network["leaves"]) != {v for v in D if D.out_degree(v) == 0}:
        raise ValueError("label every sink")
    arcs = []
    leaves = list(network["leaves"])
    new = max(D) + 1
    times = {v: 4 * i for i, v in enumerate(nx.topological_sort(D))}
    for u, v in D.edges:
        s = new
        x = new + 1
        new += 2
        arcs.extend(((u, s), (s, v), (s, x)))
        leaves.append(x)
        times[s] = times[v] - int(D.in_degree(v) == 1)
        times[x] = times[s] + 1
    return {"root": network["root"], "arcs": arcs, "leaves": leaves}, times


def grid_drawing(order, network, private, retics):
    """Draw a donor order without alternating endpoints on an integer grid."""
    slot = {v: 4 * i for i, v in enumerate(order)}
    coords = {network["root"]: (0, -1)}
    for i in order:
        a = slot[i]
        coords[i] = (a, 0)
        offsets = [0] if len(private[i]) == 1 else [-1, 1]
        for x, d in zip(private[i], offsets, strict=True):
            coords[x] = (a + d, 1)
    spans = {}
    leftmost = {}
    for (u, v), edge in retics.items():
        a, b = sorted((slot[u], slot[v]))
        spans[edge] = a, b
        leftmost[b] = min(a, leftmost.get(b, a))
    for (r, x), (a, b) in spans.items():
        m, h = (a + b) // 2, b - a - 2
        coords[r] = m, h
        coords[x] = m + (-1 if leftmost[b] < a else 1), h + 1
    return {"donor_order": order, "positions": coords}


def classification(data, draw=False, refine=False):
    G = source(data)
    order = outer_order(G)
    cactus = all(
        len(B) <= 2 or G.subgraph(B).number_of_edges() == len(B)
        for B in nx.biconnected_components(G)
    )
    linear = nx.is_forest(G) and max(dict(G.degree).values()) <= 2
    N, private, retics, time = galled(G)
    result = {
        "network": N,
        "temporal_assignment": time,
        "planar": order is not None,
        "upward_planar": order is not None,
        "root_return_planar": cactus,
        "terminal_planar": linear,
        "outerplanar": linear,
    }
    if draw and order is not None:
        result["upward_drawing"] = grid_drawing(order, N, private, retics)
    if refine:
        B, assign = binary_galled(G)
        result["binary_refinement"] = B
        result["binary_times"] = assign
    return result


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("input")
    p.add_argument("--drawing", action="store_true")
    p.add_argument("--binary", action="store_true")
    p.add_argument(
        "--pad",
        action="store_true",
        help="treat the input as a network and subdivide all arcs with private leaves",
    )
    args = p.parse_args()
    with open(args.input) as f:
        data = json.load(f)
    if args.pad:
        N, t = padded(data)
        result = {"network": N, "temporal_assignment": t}
    else:
        result = classification(data, args.drawing, args.binary)
    print(json.dumps(result, indent=2))
