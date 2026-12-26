"""A prescribed-root tree-child orientation of an unrooted 4-cuttable network."""

from collections import defaultdict


def edge(a, b):
    return (a, b) if a < b else (b, a)


def adjacency(edges):
    graph = defaultdict(list)
    for a, b in edges:
        graph[a].append(b)
        graph[b].append(a)
    return graph


def bridges(graph):
    """Iterative low-link search on a connected simple graph."""
    start = next(iter(graph))
    parent = {start: None}
    number = {start: 0}
    low = {start: 0}
    stack = [(start, iter(graph[start]))]
    result = set()
    while stack:
        vertex, adjacent = stack[-1]
        other = next(adjacent, None)
        if other is None:
            stack.pop()
            from_parent = parent[vertex]
            if from_parent is not None:
                if low[vertex] > number[from_parent]:
                    result.add(edge(vertex, from_parent))
                low[from_parent] = min(low[from_parent], low[vertex])
        elif other not in number:
            parent[other] = vertex
            number[other] = low[other] = len(number)
            stack.append((other, iter(graph[other])))
        elif other != parent[vertex]:
            low[vertex] = min(low[vertex], number[other])
    if len(number) != len(graph):
        raise ValueError("network must be connected")
    return result


def chain_cut_candidates(graph, root_edge):
    bridge = bridges(graph)
    ports = {
        v for v, adjacent in graph.items()
        if len(adjacent) == 3 and sum(edge(v, u) not in bridge for u in adjacent) == 2
    }
    chain_graph = {v: [u for u in graph[v] if u in ports and edge(v, u) not in bridge]
                   for v in ports}
    ends = [v for v, adjacent in chain_graph.items() if len(adjacent) < 2]
    marked = set()
    proposed = set()
    for start in (*ends, *chain_graph):
        if start in marked:
            continue
        route = []
        vertex = start
        while vertex not in marked:
            route.append(vertex)
            marked.add(vertex)
            fresh = [u for u in chain_graph[vertex] if u not in marked]
            if not fresh:
                break
            vertex = fresh[0]
        if len(route) < 4:
            continue
        cyclic = len(chain_graph[start]) == 2  # All path ends were visited first.
        if cyclic:
            candidates = [edge(a, b) for a, b in zip(route, route[1:] + route[:1])]
        else:
            candidates = [edge(a, b) for a, b in zip(route[1:-1], route[2:-1])]
            if candidates == [root_edge]:
                candidates = [edge(route[0], route[1])]
        proposed.add(next(candidate for candidate in candidates if candidate != root_edge))
    return proposed


def tree_with_forced_forest(graph, edges, candidates):
    """Extend the forest of non-candidates to a spanning tree in linear time."""
    forest = {v: [] for v in graph}
    for a, b in edges - candidates:
        forest[a].append(b)
        forest[b].append(a)
    component = {}
    for start in graph:
        if start in component:
            continue
        component[start] = start
        route = [(start, None)]
        for vertex, parent in route:
            for child in forest[vertex]:
                if child == parent:
                    continue
                if child in component:
                    raise ValueError("chain cuts leave a cycle in the network")
                component[child] = start
                route.append((child, vertex))
    contracted = defaultdict(list)
    for a, b in candidates:
        ca, cb = component[a], component[b]
        if ca != cb:
            original = (a, b)
            contracted[ca].append((cb, original))
            contracted[cb].append((ca, original))
    first = next(iter(component.values()))
    visited = {first}
    order = [first]
    restored = set()
    for node in order:
        for other, original in contracted[node]:
            if other not in visited:
                visited.add(other)
                order.append(other)
                restored.add(original)
    return (edges - candidates) | restored


def orient_4_cuttable(arcs, root_edge):
    """Return the new root and oriented arc set for an input with integer vertices."""
    edges = {edge(a, b) for a, b in arcs}
    root_edge = edge(*root_edge)
    graph = adjacency(edges)
    if root_edge not in edges or any(len(neighbors) not in (1, 3) for neighbors in graph.values()):
        raise ValueError("expected a binary network and an input edge for the root")
    if any(a == b for a, b in edges):
        raise ValueError("the network must be simple")
    candidates = chain_cut_candidates(graph, root_edge)
    tree = tree_with_forced_forest(graph, edges, candidates)
    root = max(graph) + 1
    a, b = root_edge
    rooted_tree = adjacency((tree - {root_edge}) | {edge(root, a), edge(root, b)})
    rank = {root: 0}
    order = [root]
    result = set()
    for parent in order:
        for child in rooted_tree[parent]:
            if child not in rank:
                rank[child] = len(order)
                order.append(child)
                result.add((parent, child))
    for a, b in edges - tree:
        result.add((a, b) if rank[a] < rank[b] else (b, a))
    return root, result


def pad_edges(arcs, q):
    """Subdivide each nonbridge edge by q new port vertices, each with a new leaf."""
    edges = {edge(a, b) for a, b in arcs}
    graph = adjacency(edges)
    keep = bridges(graph)
    result = set(keep)
    next_node = max(graph) + 1
    for a, b in edges - keep:
        prior = a
        for _ in range(q):
            port, leaf = next_node, next_node + 1
            next_node += 2
            result.add(edge(prior, port))
            result.add(edge(port, leaf))
            prior = port
        result.add(edge(prior, b))
    return result
