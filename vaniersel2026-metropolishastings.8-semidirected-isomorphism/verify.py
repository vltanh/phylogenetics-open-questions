"""Verify two-leaf rootings and mixed-graph isomorphisms using NetworkX."""

from itertools import combinations
from random import Random

import networkx as nx
from networkx.algorithms.isomorphism import DiGraphMatcher, GraphMatcher


def rooted_network(graph, pick):
    """Use vertex names during construction only, without internal node labels."""
    root, hub = ("root",), ("hub",)
    dag = nx.DiGraph()
    dag.add_edges_from([(root, hub), (root, ("spoke", pick))])
    for v in graph:
        spoke = ("spoke", v)
        if v != pick:
            dag.add_edge(hub, spoke)
        for b in (0, 1):
            dag.add_edge(spoke, ("terminal", b))
    for ends in graph.edges:
        edge = frozenset(ends)
        join, fork = ("join", edge), ("fork", edge)
        for v in ends:
            dag.add_edge(("spoke", v), join)
        dag.add_edge(join, fork)
        for b in (0, 1):
            dag.add_edge(fork, ("terminal", b))
    for b in (0, 1):
        dag.add_edge(("terminal", b), ("leaf", b))
        dag.nodes[("leaf", b)]["label"] = b
    return dag


def deorient(dag):
    """Represent an undirected edge by two opposite incidences in the checker."""
    parents = [v for v in dag if dag.in_degree(v) == 0]
    assert len(parents) == 1
    root, = parents
    a, b = dag.successors(root)
    mixed = nx.DiGraph()
    mixed.add_nodes_from((v, data) for v, data in dag.nodes(data=True) if v != root)
    for u, v in dag.edges:
        if u == root:
            continue
        mixed.add_edge(u, v)
        if dag.in_degree(v) < 2:
            mixed.add_edge(v, u)
    mixed.add_edges_from([(a, b), (b, a)])
    return mixed


def match(a, b):
    return DiGraphMatcher(a, b, node_match=lambda u, v: u.get("label") == v.get("label"))


def check_root(graph):
    representative = None
    for v in graph:
        dag = rooted_network(graph, v)
        assert nx.is_directed_acyclic_graph(dag)
        assert nx.dag_longest_path_length(dag) <= 6
        assert nx.is_weakly_connected(dag)
        assert sum(dag.out_degree(x) == 0 for x in dag) == 2
        for x in dag:
            incoming, outgoing = dag.in_degree(x), dag.out_degree(x)
            assert ((incoming == 0 and outgoing == 2)
                    or (incoming == 1 and outgoing != 1)
                    or (incoming >= 2 and outgoing == 1))
            if incoming >= 2:
                assert all(dag.in_degree(y) == 1 for y in dag.successors(x))
        network = deorient(dag)
        if representative is None:
            representative = network
        else:
            assert nx.utils.graphs_equal(network, representative)
    return representative


def main():
    rng = Random(254)
    graphs = [g for g in nx.graph_atlas_g() if 3 <= len(g) <= 5]
    networks = [check_root(g) for g in graphs]
    automorphisms = 0
    for g, network in zip(graphs, networks):
        count = sum(1 for _ in GraphMatcher(g, g).isomorphisms_iter())
        assert count == sum(1 for _ in match(network, network).isomorphisms_iter())
        automorphisms += count
        # Permute the input vertices; use unrelated network names to ensure
        # GraphMatcher sees only the two explicit leaf labels.
        shuffled = list(g)
        rng.shuffle(shuffled)
        alternate = nx.relabel_nodes(g, dict(zip(g, shuffled)))
        target = nx.convert_node_labels_to_integers(deorient(rooted_network(alternate, shuffled[0])))
        assert match(network, target).is_isomorphic()
    for i, j in combinations(range(len(graphs)), 2):
        assert not match(networks[i], networks[j]).is_isomorphic()
    print(f"{len(graphs)} graph types on 3–5 vertices; every possible root spoke verified.")
    print(f"All {len(graphs)*(len(graphs)-1)//2} nonisomorphic pairs distinguished.")
    print(f"Counts agree for all {automorphisms} automorphisms; all relabelings tested passed.")


if __name__ == "__main__":
    main()
