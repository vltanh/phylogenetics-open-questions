"""Recover a cuttable network from unit shortest leaf distances under the paper's promise."""

from collections import defaultdict
from itertools import combinations, count


def edge(x, y):
    return (x, y) if x < y else (y, x)


def adjacency(edges, vertices):
    graph = {v: [] for v in vertices}
    for x, y in edges:
        graph[x].append(y)
        graph[y].append(x)
    return graph


def components(graph):
    seen = set()
    for start in graph:
        if start in seen:
            continue
        route = [start]
        seen.add(start)
        for vertex in route:
            for child in graph[vertex]:
                if child not in seen:
                    seen.add(child)
                    route.append(child)
        yield route


def traverse_path(graph, vertices):
    endpoint = next(v for v in vertices if len(graph[v]) == 1)
    route = [endpoint]
    previous = None
    for vertex in route:
        route.extend(u for u in graph[vertex] if u != previous)
        previous = vertex
    return route


def reconstruct_tree(length, leaves, fresh):
    """Grünewald et al.'s cherry algorithm with a partial triplet-cover matrix."""
    labels = set(leaves)
    data = {edge(x, y): length[edge(x, y)] for x, y in combinations(leaves, 2)
            if edge(x, y) in length}
    deleted = []

    def pendant(x, neighbors):
        sums = (data[edge(x, y)] + data[edge(x, z)] - data[edge(y, z)]
                for y, z in combinations(neighbors[x], 2) if edge(y, z) in data)
        return min(sums) // 2

    while len(labels) > 3:
        neighbors = adjacency(data, labels)
        weight = {x: pendant(x, neighbors) for x in labels}
        x, y = next((x, y) for (x, y), d in data.items() if d == weight[x] + weight[y])
        deleted.append((x, y, weight[x], weight[y]))
        for z in neighbors[x]:
            if z != y:
                data[edge(y, z)] = data[edge(x, z)] + weight[y] - weight[x]
            del data[edge(x, z)]
        labels.remove(x)

    if len(labels) == 2:
        graph = {tuple(sorted(labels)): next(iter(data.values()))}
    else:
        neighbors = adjacency(data, labels)
        center = next(fresh)
        graph = {edge(x, center): pendant(x, neighbors) for x in labels}
    for x, y, a, b in reversed(deleted):
        parent_edge = next(e for e in graph if y in e)
        other = parent_edge[0] if y == parent_edge[1] else parent_edge[1]
        center = next(fresh)
        graph[edge(center, other)] = graph.pop(parent_edge) - b
        graph[edge(center, x)] = a
        graph[edge(center, y)] = b
    return graph


def expand_tree(weighted, fresh):
    graph = defaultdict(list)
    for (a, b), length in weighted.items():
        assert length > 0
        path = [a] + [next(fresh) for _ in range(length - 1)] + [b]
        for x, y in zip(path, path[1:]):
            graph[x].append(y)
            graph[y].append(x)
    return graph


def tree_walk(graph, source):
    distance = {source: 0}
    parent = {}
    order = [source]
    for vertex in order:
        for child in graph[vertex]:
            if child not in distance:
                distance[child] = distance[vertex] + 1
                parent[child] = vertex
                order.append(child)
    return distance, parent


def recover(labels, matrix, threshold):
    """Use pairwise leaf distances on distinct integers and the promised threshold."""
    labels = tuple(sorted(labels))
    next_node = count(max(labels) + 1)
    visible = {label: next(next_node) for label in labels}
    rows = {edge(visible[a], visible[b]): matrix[edge(a, b)] - 2
            for a, b in combinations(labels, 2)}
    visible_edges = {e for e, d in rows.items() if d == 1}
    visible_graph = adjacency(visible_edges, visible.values())
    pendant_edges = {edge(a, p) for a, p in visible.items()}
    if all(len(neighbors) == 2 for neighbors in visible_graph.values()):
        return visible_edges | pendant_edges

    chains = []
    ambiguous = set()
    long_vertices = set()
    for vertices in components(visible_graph):
        if len(vertices) - 1 >= threshold:
            route = traverse_path(visible_graph, vertices)
            ends = edge(route[0], route[-1])
            chains.append(ends)
            if len(route) - 1 == threshold:
                ambiguous.add(ends)
            long_vertices.update(vertices)
    terminals = set(v for ends in chains for v in ends)
    short = {e: d for e, d in rows.items()
             if d < threshold or (d == threshold and e not in ambiguous)}
    terminal_edges = {e for e in short if set(e) <= terminals}
    near_terminals = adjacency(terminal_edges, terminals)

    forest = {}
    for leaf_set in components(near_terminals):
        tree = reconstruct_tree(short, leaf_set, next_node)
        forest.update(expand_tree(tree, next_node))

    # Rooting each component at each of its terminals gives exact distances
    # and paths for placing labels of old short chains.
    walks = {leaf: tree_walk(forest, leaf) for leaf in terminals}
    location = {}
    for port in set(visible.values()) - long_vertices:
        close = {leaf: short[edge(leaf, port)] for leaf in terminals
                 if edge(leaf, port) in short}
        first, last = next((a, b) for a, b in combinations(close, 2)
                           if walks[a][0].get(b) == close[a] + close[b])
        step = last
        for _ in range(close[last]):
            step = walks[first][1][step]
        assert step not in location
        location[step] = port
    forest_edges = {edge(location.get(a, a), location.get(b, b))
                    for a, neighbors in forest.items() for b in neighbors}
    return visible_edges | pendant_edges | forest_edges
