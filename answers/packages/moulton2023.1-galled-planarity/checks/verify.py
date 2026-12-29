"""Check graph predicates on actual networks and the coordinates on straight segments."""

import sys
from collections import Counter
from itertools import combinations
from pathlib import Path

import networkx as nx

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "algorithm"))
from galled import classification, cone, padded


def planar(G):
    return nx.check_planarity(G)[0]


def marked_planar(N):
    H = nx.Graph(N["arcs"])
    H.add_edges_from((-1, v) for v in [N["root"], *N["leaves"]])
    return planar(H)


def actual(N):
    H = nx.Graph(N["arcs"])
    R = H.copy()
    R.add_edges_from((N["root"], x) for x in N["leaves"])
    return planar(H), planar(R), marked_planar(N), planar(cone(H)[0])


def classes(N, times, binary=False, galled=False):
    D = nx.DiGraph(N["arcs"])
    assert nx.is_directed_acyclic_graph(D)
    root = N["root"]
    leaves = set(N["leaves"])
    support = nx.DiGraph()
    support.add_nodes_from(D)
    assert set(nx.transitive_reduction(D).edges) == set(D.edges)
    for v in D:
        i = D.in_degree(v)
        o = D.out_degree(v)
        assert (i == 0) == (v == root) and (o == 0) == (v in leaves)
        if o:
            assert any(D.in_degree(w) == 1 for w in D[v])
        if i:
            support.add_edge(next(iter(D.predecessors(v))), v)
        if binary:
            assert (i, o) in [(0, 2), (1, 2), (2, 1), (1, 0)]
        if i > 1 and galled:
            a, b = list(D.predecessors(v))
            paths = [nx.shortest_path(D, root, x) for x in (a, b)]
            assert all(D.in_degree(z) <= 1 for p in paths for z in p)
            assert not nx.has_path(D, a, b) and not nx.has_path(D, b, a)
            assert set(D[v]) <= leaves
    assert (
        nx.is_arborescence(support)
        and {v for v in support if not support.out_degree(v)} == leaves
    )
    for u, v in D.edges:
        assert times[u] == times[v] if D.in_degree(v) > 1 else times[u] < times[v]


def check_grid(result):
    draw = result["upward_drawing"]
    order = draw["donor_order"]
    pos = draw["positions"]
    N = nx.DiGraph(result["network"]["arcs"])
    assert pos[result["network"]["root"]] == (0, -1)
    assert all(pos[v] == (4 * i, 0) for i, v in enumerate(order))
    intervals = {}
    for v in N:
        if N.in_degree(v) == 2:
            a, b = sorted(pos[p][0] for p in N.predecessors(v))
            intervals[v] = a, b
            assert pos[v] == ((a + b) // 2, b - a - 2)
    for (a, b), (c, d) in combinations(intervals.values(), 2):
        assert not (a < c < b < d or c < a < d < b)
    for u, v in N.edges:
        assert pos[u][1] < pos[v][1]
    for v in order:
        private = sorted(pos[w] for w in N[v] if N.out_degree(w) == 0)
        x = pos[v][0]
        assert private == (
            [(x - 1, 1), (x + 1, 1)] if all(not N[w] for w in N[v]) else [(x, 1)]
        )
    for v, (a, b) in intervals.items():
        x, y = pos[v]
        (w,) = N[v]
        slope = -1 if any(c < a and d == b for c, d in intervals.values()) else 1
        assert pos[w] == (x + slope, y + 1)


if __name__ == "__main__":
    counts = Counter()
    for n in range(2, 6):
        pairs = list(combinations(range(n), 2))
        for mask in range(1 << len(pairs)):
            edges = [e for i, e in enumerate(pairs) if mask >> i & 1]
            data = {"n": n, "edges": edges}
            R = classification(data, draw=True, refine=True)
            assert actual(R["network"]) == (
                R["planar"],
                R["root_return_planar"],
                R["terminal_planar"],
                R["outerplanar"],
            )
            classes(R["network"], R["temporal_assignment"], galled=True)
            classes(R["binary_refinement"], R["binary_times"], binary=True, galled=True)
            counts["source_graphs"] += 1
            if R["upward_planar"]:
                check_grid(R)
                counts["grid_drawings"] += 1
    for n in range(2, 6):
        pairs = list(combinations(range(n), 2))
        for mask in range(1 << len(pairs)):
            arcs = [e for j, e in enumerate(pairs) if mask >> j & 1]
            if {v for _, v in arcs} != set(range(1, n)):
                continue
            orig = {
                "root": 0,
                "arcs": arcs,
                "leaves": sorted(set(range(n)) - {u for u, _ in arcs}),
            }
            N, times = padded(orig)
            classes(N, times)
            H = nx.Graph(arcs)
            cactus = all(
                H.subgraph(c).number_of_edges() == len(c)
                for c in nx.biconnected_components(H)
                if len(c) > 2
            )
            actual_p, _, term, outer = actual(N)
            assert actual_p == planar(H) and term == outer == cactus
            counts["padded_DAGs"] += 1
    for H in [nx.complete_graph(6), nx.complete_bipartite_graph(3, 3)]:
        R = classification({"n": len(H), "edges": list(H.edges)}, refine=True)
        assert not planar(nx.Graph(R["binary_refinement"]["arcs"]))
    print(dict(counts))
    print("Both larger binary nonplanar examples independently checked.")
