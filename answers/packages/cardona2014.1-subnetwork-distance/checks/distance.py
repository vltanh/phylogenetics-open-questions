"""Exact subnetwork distance for DAGs in which every nonsink has a one-parent child.

Input is a dictionary of vertex -> children and a dictionary of sink -> taxon.
Taxon names must be distinct and comparable. Unary vertices are retained.
"""
from collections import Counter
from fractions import Fraction
from graphlib import TopologicalSorter


def cone(graph, root):
    seen = {root}
    stack = [root]
    while stack:
        for child in graph[stack.pop()]:
            if child not in seen:
                seen.add(child)
                stack.append(child)
    return {v: graph[v] for v in seen}


def canonical_code(graph, labels):
    indegrees = Counter(child for children in graph.values() for child in children)
    keys = {}
    # graphlib expects predecessors; supplying children visits the sinks first.
    for v in TopologicalSorter(graph).static_order():
        if not graph[v]:
            keys[v] = (labels[v], 0)
            continue
        choices = [(keys[c][0], keys[c][1] + 1) for c in graph[v] if indegrees[c] == 1]
        if not choices:
            raise ValueError("A nonsink has no child of indegree one")
        keys[v] = min(choices)
    vertices = tuple(sorted(keys.values()))
    arcs = tuple(sorted((keys[v], keys[c]) for v, children in graph.items() for c in children))
    return vertices, arcs


def inventory(graph, labels):
    if set(labels) != {v for v in graph if not graph[v]} or len(set(labels.values())) != len(labels):
        raise ValueError("Supply distinct labels for exactly the sinks")
    return Counter(canonical_code(cone(graph, v), labels) for v in graph)


def distance(graph, labels, other, other_labels):
    a, b = inventory(graph, labels), inventory(other, other_labels)
    return Fraction((a - b).total() + (b - a).total(), 2)
