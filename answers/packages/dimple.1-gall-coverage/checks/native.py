"""Check rooted seed topologies against DIMPLE's pinned network utility."""

from hashlib import sha256
from itertools import combinations
from pathlib import Path
from runpy import run_path
import sys

import networkx as nx


SOURCE_DIGEST = "4c0db2f5e6d2c7b39a898595f91cb5b1ba1942de8aac7b50b36d54a999a21305"


def network(initial, ordinary, hybrid, outside=False):
    graph = nx.DiGraph()
    root = "gall" if outside else "node_0"
    graph.add_edge("seed", "node_0")
    if outside:
        graph.add_edges_from([("node_0", root), ("node_0", "other")])
    graph.add_edges_from([(root, "join"), ("join", hybrid)])
    u = root
    for i, x in enumerate(initial + (ordinary,)):
        v = f"branch_{i}"
        graph.add_edges_from([(u, v), (v, x)])
        u = v
    graph.add_edge(u, "join")
    return graph


def clusters(graph):
    assert nx.is_arborescence(graph)
    leaves = {v for v in graph if not graph.out_degree(v)}
    return {frozenset(C) for v in graph
            if len(C := leaves.intersection(nx.descendants(graph, v))) >= 2}


def main(path):
    if sha256(path.read_bytes()).hexdigest() != SOURCE_DIGEST:
        raise ValueError("expected the pinned DIMPLE network_util.py source")
    extract = run_path(str(path))["extract_subnetwork_by_leaves"]
    for d in range(2, 9):
        p, h = d-2, d-1
        initial = tuple(range(d-2))
        a = network(initial, p, h)
        b = network(initial, h, p)
        for size in range(1, d+1):
            for Y in combinations(range(d), size):
                order = (h,) + Y[:-1] if h in Y and p not in Y else Y
                expected = {frozenset(order[j:]) for j in range(len(order)-1)}
                ca, cb = (clusters(extract(n, Y)) for n in (a, b))
                assert ca == expected
                assert (ca != cb) == (((p in Y) != (h in Y)) and len(Y) >= 3)
    for size in range(1, 5):
        for Y in combinations((0, 1, 2, "other"), size):
            a, b = network((0,), 1, 2, True), network((0,), 2, 1, True)
            assert clusters(extract(a, Y)) == clusters(extract(b, Y))
    print("The cleaned topology agrees with the one-arm formula and the pendant ambiguity.")


if __name__ == "__main__":
    main(Path(sys.argv[1]))
