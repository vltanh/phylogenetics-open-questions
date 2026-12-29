"""Compare the bounded-level algorithm with exact cover by induced paths."""

from functools import lru_cache
from itertools import combinations

import networkx as nx

from recognize import decompose, recognizes


def direct_partition(dag):
    """List induced paths ending at sinks, then cover the vertices exactly."""
    paths = {v: [] for v in dag}
    pending = [(v, frozenset({v})) for v in dag if dag.out_degree(v) == 0]
    while pending:
        first, path = pending.pop()
        for v in path:
            paths[v].append(path)
        for source in dag.predecessors(first):
            # Acyclicity excludes an arc back to source from inside the path.
            if path.isdisjoint(set(dag.successors(source)) - {first}):
                pending.append((source, path | {source}))

    @lru_cache(maxsize=None)
    def cover(remaining):
        if not remaining:
            return True
        v = min(remaining)
        return any(cover(remaining - path)
                   for path in paths[v] if path <= remaining)

    return cover(frozenset(dag))


def check_decomposition(dag):
    bags, tree = decompose(dag)
    assert nx.is_tree(tree)
    containing = {v: {i for i, bag in enumerate(bags) if v in bag} for v in dag}
    for nodes in containing.values():
        assert nodes and nx.is_weakly_connected(tree.subgraph(nodes))
    for a, b in dag.edges:
        assert containing[a] & containing[b]
    blocks = nx.biconnected_components(dag.to_undirected())
    k = max((sum(dag.in_degree(v) >= 2 for v in block)
             for block in blocks if len(block) >= 3), default=0)
    assert max(map(len, bags)) <= k + 2


def check_small():
    counts = []
    for n in range(6):
        edges = list(combinations(range(n), 2))
        yes = 0
        for mask in range(1 << len(edges)):
            dag = nx.DiGraph()
            dag.add_nodes_from(range(n))
            dag.add_edges_from(edge for i, edge in enumerate(edges) if mask >> i & 1)
            check_decomposition(dag)
            actual = recognizes(dag)
            assert actual == direct_partition(dag), (n, mask, list(dag.edges))
            yes += actual
        counts.append((n, yes, (1 << len(edges)) - yes))
    return counts


def check_families():
    # A single cycle block has one reticulation of arbitrarily large indegree.
    # Each spoke vertex has a private leaf. Removing two forces competing
    # predecessors for the same reticulation.
    width = 80
    hub = width + 1
    dag = nx.DiGraph()
    dag.add_edge(hub, hub + 1)
    for spoke in range(1, width + 1):
        dag.add_edges_from([(0, spoke), (spoke, hub), (spoke, hub + 1 + spoke)])
    check_decomposition(dag)
    assert recognizes(dag)
    dag.remove_nodes_from([hub + 2, hub + 3])
    assert not recognizes(dag)

    # A chain of independent diamond blocks joined by bridges. Choosing both
    # side leaves in each block and isolating its join if needed gives paths.
    chain = nx.DiGraph()
    for i in range(60):
        root, left, right, join, leaf1, leaf2 = range(6*i, 6*i+6)
        chain.add_edges_from([(root, left), (root, right), (left, join),
                              (right, join), (left, leaf1), (right, leaf2)])
        if i:
            chain.add_edge(root - 3, root)
    chain.add_edge(join, leaf2 + 1)
    check_decomposition(chain)
    assert recognizes(chain)
    # Both reticulations have only one possible successor.
    network = nx.DiGraph([(0, 1), (0, 2), (1, 3), (1, 4), (2, 3),
                          (2, 4), (3, 5), (4, 5), (5, 6), (0, 7)])
    assert not recognizes(network)
    assert not direct_partition(network)

    triangle = nx.DiGraph([(0, 1), (1, 2), (0, 2)])
    assert not recognizes(triangle)
    assert recognizes(nx.DiGraph([(0, 1), (1, 2)]))


if __name__ == "__main__":
    for n, yes, no in check_small():
        print(f"{n} vertices: {yes} yes, {no} no")
    check_families()
    print("All decomposition, exact-cover and family checks passed.")
