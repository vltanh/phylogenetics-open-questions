"""Independent circle-order, exact drawing, and binary minor checks."""

import sys
from itertools import combinations, permutations
from pathlib import Path

import networkx as nx

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "algorithm"))
from galled import binary_galled, classification


def noncrossing(order, edges):
    position = {v: i for i, v in enumerate(order)}
    intervals = [tuple(sorted((position[u], position[v]))) for u, v in edges]
    return all(
        not (a < c < b < d or c < a < d < b)
        for (a, b), (c, d) in combinations(intervals, 2)
    )


def circle_order_exists(n, edges):
    return any(noncrossing((0, *order), edges) for order in permutations(range(1, n)))


def orientation(a, b, c):
    cross = (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])
    return (cross > 0) - (cross < 0)


def overlaps(a, b, c, d):
    for k in (0, 1):
        if max(min(a[k], b[k]), min(c[k], d[k])) > min(
            max(a[k], b[k]), max(c[k], d[k])
        ):
            return False
    return (
        orientation(a, b, c) * orientation(a, b, d) <= 0
        and orientation(c, d, a) * orientation(c, d, b) <= 0
    )


def check_drawing(net, drawing, n):
    points = {int(v): tuple(p) for v, p in drawing["positions"].items()}
    arcs = net["arcs"]
    assert set(points) == {v for edge in arcs for v in edge}
    assert all(type(u) is int and -1 <= u < 4 * n for xy in points.values() for u in xy)
    assert all(points[a][1] < points[b][1] for a, b in arcs)
    assert len(set(points.values())) == len(points)
    for (a, b), (c, d) in combinations(arcs, 2):
        joint = {a, b}.intersection((c, d))
        if not joint:
            assert not overlaps(points[a], points[b], points[c], points[d])
            continue
        (v,) = joint
        p = points[v]
        q = points[b if a == v else a]
        r = points[d if c == v else c]
        if not orientation(p, q, r):
            assert (q[0] - p[0]) * (r[0] - p[0]) + (q[1] - p[1]) * (r[1] - p[1]) < 0


def check_binary_minor(G):
    net, times = binary_galled(G)
    directed = nx.DiGraph(net["arcs"])
    threshold = 2 * len(G) + 2
    backbone = {v for v, t in times.items() if t < threshold}
    assert nx.is_connected(directed.subgraph(backbone).to_undirected())
    assert net["root"] in backbone
    assert all(directed.in_degree(v) == 1 or v == net["root"] for v in backbone)

    def donor_heads(v):
        if v not in backbone:
            yield v
        else:
            for child in directed.successors(v):
                yield from donor_heads(child)

    owners = {v: len(G) for v in backbone}
    for donor, head in zip(G, donor_heads(net["root"]), strict=True):
        assert directed.in_degree(head) == 1
        v = head
        while True:
            assert v not in owners
            owners[v] = donor
            continuations = [
                w
                for w in directed.successors(v)
                if directed.in_degree(w) == 1 and directed.out_degree(w)
            ]
            if not continuations:
                break
            (v,) = continuations
    for r in directed:
        if directed.in_degree(r) == 2:
            a, b = (owners[v] for v in directed.predecessors(r))
            assert G.has_edge(a, b)
            owners[r] = a
    for owner in (*G.nodes, len(G)):
        nodes = [v for v, new in owners.items() if new == owner]
        assert nodes and nx.is_connected(directed.subgraph(nodes).to_undirected())
    contracted = {
        tuple(sorted((owners[a], owners[b])))
        for a, b in net["arcs"]
        if a in owners and b in owners and owners[a] != owners[b]
    }
    expected = {tuple(sorted(edge)) for edge in G.edges}
    assert contracted == expected | {(v, len(G)) for v in G}


def run():
    for n in range(2, 6):
        candidates = list(combinations(range(n), 2))
        for mask in range(1 << len(candidates)):
            edges = [e for i, e in enumerate(candidates) if mask & (1 << i)]
            result = classification({"n": n, "edges": edges}, draw=True)
            assert result["planar"] == circle_order_exists(n, edges)
            if result["upward_planar"]:
                drawing = result["upward_drawing"]
                assert noncrossing(drawing["donor_order"], edges)
                check_drawing(result["network"], drawing, n)
            G = nx.Graph()
            G.add_nodes_from(range(n))
            G.add_edges_from(edges)
            check_binary_minor(G)
    for n in (6, 7, 10):
        check_binary_minor(nx.complete_graph(n))
    for n in (8, 19, 64):
        for apex in (0, n - 1, n // 2):
            edges = [(apex, v) for v in range(n) if v != apex]
            edges += [(v, v + 1) for v in range(n - 1) if apex not in (v, v + 1)]
            result = classification({"n": n, "edges": edges}, draw=True)
            check_drawing(result["network"], result["upward_drawing"], n)
    print(
        "Independent circle orders, integer segment intersections and binary cone minors passed."
    )


if __name__ == "__main__":
    run()
