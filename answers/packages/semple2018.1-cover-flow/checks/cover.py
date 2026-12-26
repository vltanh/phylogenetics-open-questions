"""Minimum constructive tree covers for binary phylogenetic networks."""
from collections import deque
from itertools import product
import json
import sys

import networkx as nx


def pieces(graph):
    """Yield (induced subgraph, marked destinations) for each bridge component."""
    if not graph or not nx.is_directed_acyclic_graph(graph):
        raise ValueError("expected a nonempty directed acyclic graph")
    roots = [v for v, d in graph.in_degree if d == 0]
    if len(roots) != 1:
        raise ValueError("expected one root")
    for v in graph:
        deg = (graph.in_degree(v), graph.out_degree(v))
        if v == roots[0]:
            if deg != (0, 2) and not (len(graph) == 1 and deg == (0, 0)):
                raise ValueError("invalid root degree")
        elif deg not in {(1, 0), (1, 2), (2, 1)}:
            raise ValueError("invalid vertex degrees")
    undirected = graph.to_undirected()
    bridges = {((u, v) if graph.has_edge(u, v) else (v, u))
               for u, v in nx.bridges(undirected)}
    undirected.remove_edges_from(bridges)
    marks = {u for u, _ in bridges} | {x for x, d in graph.out_degree if d == 0}
    return bridges, [(graph.subgraph(c), c & marks)
                     for c in nx.connected_components(undirected)]


def local_masks(block, marks):
    """Map distinct surviving reticulation masks to a full local witness."""
    order = list(nx.topological_sort(block))
    parents = {v: list(block.predecessors(v)) for v in order}
    retics = [v for v in order if len(parents[v]) == 2]
    labels = {(u, v): 1 << (2 * i + j)
              for i, v in enumerate(retics) for j, u in enumerate(parents[v])}
    masks = {}
    for bits in product((0, 1), repeat=len(retics)):
        selected = {v: parents[v][b] for v, b in zip(retics, bits)}
        reached = set(marks)
        arcs = []
        mask = 0
        for v in reversed(order):
            if v not in reached or not parents[v]:
                continue
            u = selected.get(v, parents[v][0])
            reached.add(u)
            arcs.append((u, v))
            mask |= labels.get((u, v), 0)
        masks.setdefault(mask, arcs)
    return masks, (1 << len(labels)) - 1


def shortest_union(masks, target):
    """A minimum positive list of masks, with multiplicity allowed."""
    if target == 0:
        return [0]
    queue = deque([0])
    via = {0: None}
    while queue:
        here = queue.popleft()
        for mask in masks:
            nxt = here | mask
            if nxt in via:
                continue
            via[nxt] = here, mask
            if nxt == target:
                path = []
                while nxt:
                    nxt, step = via[nxt]
                    path.append(step)
                return path
            queue.append(nxt)
    raise ValueError("target cannot be reached")


def positive_count(masks, target, k):
    """Count ordered full-cover tuples of distinct-mask options (repeats allowed)."""
    zeta = [0] * (target + 1)
    for mask in masks:
        zeta[mask] = 1
    for j in range(target.bit_length()):
        b = 1 << j
        for y in range(target + 1):
            if y & b:
                zeta[y] += zeta[y ^ b]
    return sum((-1 if (target ^ y).bit_count() % 2 else 1) * a**k
               for y, a in enumerate(zeta))


def path_cover(block, target):
    """One-terminal cover via maximum matching between two copies of the arc poset."""
    arcs = list(block.edges)
    if not arcs:
        return [[]]
    source = next(v for v, d in block.in_degree if not d)
    graph = nx.Graph()
    left = [(0, e) for e in arcs]
    graph.add_nodes_from(left)
    graph.add_nodes_from((1, e) for e in arcs)
    reachable = {v: nx.descendants(block, v) | {v} for v in block}
    for e in arcs:
        for f in arcs:
            if f[0] in reachable[e[1]]:
                graph.add_edge((0, e), (1, f))
    matching = nx.bipartite.maximum_matching(graph, top_nodes=left)
    result = []
    for first in arcs:
        if (1, first) in matching:
            continue
        cursor = source
        chain = []
        e = first
        while True:
            prefix = nx.shortest_path(block, cursor, e[0])
            chain.extend(zip(prefix, prefix[1:]))
            chain.append(e)
            cursor = e[1]
            if (0, e) not in matching:
                break
            e = matching[(0, e)][1]
        suffix = nx.shortest_path(block, cursor, target)
        chain.extend(zip(suffix, suffix[1:]))
        result.append(chain)
    return result


def minimum_cover(graph, use_matching=True):
    bridges, blocks = pieces(graph)
    witnesses = []
    for block, marks in blocks:
        if use_matching and len(marks) == 1:
            witnesses.append(path_cover(block, next(iter(marks))))
            continue
        masks, target = local_masks(block, marks)
        witnesses.append([masks[m] for m in shortest_union(masks, target)])
    k = max(map(len, witnesses))
    result = [set(bridges) for _ in range(k)]
    for local in witnesses:
        for i, edges in enumerate(result):
            edges.update(local[i % len(local)])
    return result


if __name__ == "__main__":
    # JSON permits the isolated one-taxon network via an explicit vertex list.
    data = json.load(sys.stdin)
    network = nx.DiGraph()
    network.add_nodes_from(data["vertices"])
    network.add_edges_from(data["arcs"])
    answer = minimum_cover(network)
    print(json.dumps({"minimum": len(answer),
                      "embeddings": [list(map(list, e)) for e in answer]}))
