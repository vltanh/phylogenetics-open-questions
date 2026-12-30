"""Decide whether a simple DAG has a leaf induced path partition.

As a script, read {"vertices": n, "arcs": [[u,v], ...]} from standard input.
Vertices in the JSON representation are numbered from 0 through n-1.
"""

import json
import sys
from collections import defaultdict
from itertools import combinations, product

import networkx as nx


def decompose(dag):
    """Return a rooted bag tree; children follow parents in the returned order."""
    bags = []
    links = nx.Graph()

    def bag(vertices):
        index = len(bags)
        bags.append(tuple(sorted(vertices)))
        links.add_node(index)
        return index

    underlying = dag.to_undirected()
    root = bag(())
    vertex_bags = {v: bag((v,)) for v in dag}
    for component in nx.connected_components(underlying):
        links.add_edge(root, vertex_bags[next(iter(component))])

    for edges in nx.biconnected_component_edges(underlying):
        block = nx.Graph(edges)
        if block.number_of_edges() == 1:
            hub = bag(block)
            for v in block:
                links.add_edge(vertex_bags[v], hub)
            continue
        reticulations = {v for v in block if dag.in_degree(v) >= 2}
        hub = bag(reticulations)
        occurrence = dict.fromkeys(reticulations, hub)
        block.remove_nodes_from(reticulations)
        for v in block:
            if v in occurrence:
                continue
            occurrence[v] = bag(reticulations | {v})
            links.add_edge(hub, occurrence[v])
            for parent, child in nx.bfs_edges(block, v):
                occurrence[child] = bag(reticulations | {parent, child})
                links.add_edge(occurrence[parent], occurrence[child])
        for v, index in occurrence.items():
            links.add_edge(index, vertex_bags[v])

    return bags, nx.bfs_tree(links, root)


def assign_arcs(dag, bags):
    """Assign each arc to one containing bag and express it in bag coordinates."""
    owned = [[] for _ in bags]
    seen = set()
    for node, vertices in enumerate(bags):
        for i, j in combinations(range(len(vertices)), 2):
            u, v = vertices[i], vertices[j]
            if dag.has_edge(v, u):
                u, v, i, j = v, u, j, i
            if (u, v) not in seen and dag.has_edge(u, v):
                owned[node].append((i, j))
                seen.add((u, v))
    return owned


def move_bits(mask, source, target):
    """Translate the two degree bits of each specified vertex to new positions."""
    result = 0
    for i, j in zip(source, target):
        result |= ((mask >> (2 * i)) & 3) << (2 * j)
    return result


def recognizes(dag):
    """Return the decision for a DAG on integer vertices."""
    if dag.is_multigraph() or not nx.is_directed_acyclic_graph(dag):
        raise ValueError("expected a finite simple directed acyclic graph")
    bags, decomposition = decompose(dag)
    palette = range(max(map(len, bags)))
    owned = assign_arcs(dag, bags)
    messages = {}
    for node in reversed(list(nx.topological_sort(decomposition))):
        vertices = bags[node]
        parent = next(decomposition.predecessors(node), None)
        keep = [i for i, v in enumerate(vertices)
                if parent is not None and v in bags[parent]]
        # On forgetting a non-sink, its outgoing bit must have been set.
        required = sum(1 << (2 * i) for i, v in enumerate(vertices)
                       if i not in keep and dag.out_degree(v))
        children = []
        for child in decomposition.successors(node):
            positions = [i for i, v in enumerate(vertices) if v in bags[child]]
            table = messages.pop(child)
            for colors, masks in table.items():
                table[colors] = {move_bits(mask, range(len(positions)), positions)
                                 for mask in masks}
            children.append((positions, table))

        message = defaultdict(set)
        for colors in product(palette, repeat=len(vertices)):
            degrees = 0
            for tail, head in owned[node]:
                if colors[tail] == colors[head]:
                    arc_bits = (1 << (2 * tail)) | (2 << (2 * head))
                    if degrees & arc_bits:
                        break
                    degrees |= arc_bits
            else:
                totals = {degrees}
                for positions, table in children:
                    shared = tuple(colors[i] for i in positions)
                    totals = {a | b for a in totals for b in table.get(shared, ())
                              if not a & b}
                    if not totals:
                        break
                for total in totals:
                    if total & required == required:
                        boundary = tuple(colors[i] for i in keep)
                        message[boundary].add(move_bits(total, keep, range(len(keep))))
        messages[node] = message
    return bool(messages[0])


def main():
    data = json.load(sys.stdin)
    n = data["vertices"]
    if type(n) is not int or n < 0:
        raise ValueError("vertices must be a nonnegative integer")
    dag = nx.DiGraph()
    dag.add_nodes_from(range(n))
    for tail, head in data["arcs"]:
        if tail not in dag or head not in dag or dag.has_edge(tail, head):
            raise ValueError("invalid endpoint or duplicate arc")
        dag.add_edge(tail, head)
    print(json.dumps(recognizes(dag)))


if __name__ == "__main__":
    main()
