#!/usr/bin/env python3
"""Check every prescribed edge on synthetic 4-cuttable networks."""

from collections import Counter
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from cuttable_root import adjacency, bridges, edge, orient_4_cuttable, pad_edges


def verify_orientation(edges, root_edge):
    root, arcs = orient_4_cuttable(edges, root_edge)
    nodes = set(v for e in edges for v in e)
    assert {edge(a, b) for a, b in arcs} == (
        (edges - {root_edge}) | {edge(root, v) for v in root_edge}
    )
    indegree = Counter(b for a, b in arcs)
    children = {node: [] for node in nodes | {root}}
    for a, b in arcs:
        children[a].append(b)
    assert (indegree[root], len(children[root])) == (0, 2)
    for node in nodes:
        assert (indegree[node], len(children[node])) in {(1, 0), (1, 2), (2, 1)}
    assert all(not neighbors or any(indegree[v] == 1 for v in neighbors)
               for neighbors in children.values())
    unvisited = indegree.copy()
    order = [root]
    for parent in order:
        for child in children[parent]:
            unvisited[child] -= 1
            if not unvisited[child]:
                order.append(child)
    assert set(order) == nodes | {root}


def two_cycles():
    # Each four-cycle has a bridge attached at every vertex. Joining two
    # cycle sides by a nontrivial bridge tests downstream entry vertices.
    cycles = {edge(i, j) for i, j in ((0, 1), (1, 2), (2, 3), (3, 0),
                                     (4, 5), (5, 6), (6, 7), (7, 4), (1, 5))}
    return cycles | {edge(i, i + 8) for i in (0, 2, 3, 4, 6, 7)}


def remove_fresh_leaves(padded, original_vertices):
    graph = {v: set(neighbors) for v, neighbors in adjacency(padded).items()}
    for v in list(graph):
        if v not in original_vertices and len(graph[v]) == 1:
            (parent,) = graph.pop(v)
            graph[parent].remove(v)
    for v in list(graph):
        if v not in original_vertices:
            a, b = graph.pop(v)
            graph[a].remove(v)
            graph[b].remove(v)
            graph[a].add(b)
            graph[b].add(a)
    return {edge(a, b) for a, neighbors in graph.items() for b in neighbors}


def hamiltonian_path(graph, first, last, visited):
    if first == last:
        return len(visited) == len(graph)
    return any(hamiltonian_path(graph, neighbor, last, visited | {neighbor})
               for neighbor in graph[first] if neighbor not in visited)


def verify_support_reduction(core):
    old = set(adjacency(core))
    replaced = min(old)
    graph = adjacency(core)
    a, b, c, x, y, p, s = range(max(old) + 1, max(old) + 8)
    gadget_edges = {edge(u, v) for u in (a, b, c) for v in (x, y)}
    gadget_edges.remove(edge(a, x))
    attached = {edge(u, v) for u, v in zip(graph[replaced], (a, b, c))}
    # The support path between the two new leaves exists iff the path
    # between p and s covers all vertices after both leaves are deleted.
    substituted = adjacency({e for e in core if replaced not in e}
                            | gadget_edges | attached
                            | {edge(a, p), edge(p, s), edge(s, x)})
    cycle = any(hamiltonian_path(graph, replaced, neighbor, {replaced})
                for neighbor in graph[replaced])
    support = hamiltonian_path(substituted, p, s, {p})
    assert support == cycle
    return cycle


def run():
    tetrahedron = {edge(i, j) for i in range(4) for j in range(i)}
    cube = {edge(i, i ^ (1 << bit)) for i in range(8) for bit in range(3)}
    other = {edge(0, 1), edge(0, 2), edge(0, 3), edge(1, 4), edge(1, 5)}
    petersen = ({edge(i, (i + 1) % 5) for i in range(5)}
                | {edge(i + 5, (i + 2) % 5 + 5) for i in range(5)}
                | {edge(i, i + 5) for i in range(5)})
    assert verify_support_reduction(tetrahedron)
    assert verify_support_reduction(cube)
    assert not verify_support_reduction(petersen)
    networks = [other, two_cycles(), pad_edges(tetrahedron, 4), pad_edges(cube, 4),
                pad_edges(cube, 7)]
    for original in (tetrahedron, cube, two_cycles()):
        for q in (1, 2, 3, 4, 7):
            assert remove_fresh_leaves(pad_edges(original, q), set(adjacency(original))) == original
    tested = 0
    for edges in networks:
        for root in edges:
            verify_orientation(edges, root)
            tested += 1
        bridge = bridges(adjacency(edges))
        assert bridge <= edges
    # The stock absence of bridges certifies that an unpadded cubic core
    # cannot be admitted by the chain-cut promise check.
    try:
        orient_4_cuttable(tetrahedron, next(iter(tetrahedron)))
    except ValueError as error:
        assert str(error) == "chain cuts leave a cycle in the network"
    else:
        raise AssertionError("expected an input outside the tested cuttable class to be rejected")
    print(f"PASS: binary, acyclic, tree-child orientations at all {tested} tested root edges")
    print("PASS: exact padding inversion and two positive and one negative support-tree reductions")


if __name__ == "__main__":
    run()
