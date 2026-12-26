"""Cycle-basis-free orientation and a label-independent clique selector class."""

from argparse import ArgumentParser
from collections import deque
from itertools import combinations
import json
from pathlib import Path


def undirected(a, b):
    return min(a, b), max(a, b)


def adjacency(edges):
    result = {}
    for a, b in edges:
        result.setdefault(a, set()).add(b)
        result.setdefault(b, set()).add(a)
    return result


def bridges(graph):
    arrived, low, found = {}, {}, set()
    for start in graph:
        if start in arrived:
            continue
        arrived[start] = low[start] = len(arrived)
        path = [(start, None, iter(graph[start]))]
        while path:
            v, parent, edges = path[-1]
            w = next(edges, None)
            if w is None:
                path.pop()
                if parent is not None:
                    low[parent] = min(low[parent], low[v])
                    if low[v] > arrived[parent]:
                        found.add(undirected(parent, v))
                continue
            if w == parent:
                continue
            if w in arrived:
                low[v] = min(low[v], arrived[w])
            else:
                arrived[w] = low[w] = len(arrived)
                path.append((w, v, iter(graph[w])))
    return found


def force_orientation(edges, root_edge, reticulations):
    fresh = max(max(edge) for edge in edges) + 1
    a, b = root_edge
    subdivided = edges - {root_edge} | {undirected(a, fresh), undirected(b, fresh)}
    unused = adjacency(subdivided)
    need = {v: (0 if v == fresh else 2 if v in reticulations else 1) for v in unused}
    sources = deque([fresh])
    arcs = set()
    while sources:
        v = sources.popleft()
        for w in sorted(unused[v]):
            arcs.add((v, w))
            unused[w].remove(v)
            need[w] -= 1
            if need[w] < 0:
                return None
            if need[w] == 0:
                sources.append(w)
        unused[v].clear()
    return (fresh, arcs) if not any(need.values()) else None


def cyclic_components(graph, cut):
    visited = set()
    for start in graph:
        if start in visited:
            continue
        members = [start]
        visited.add(start)
        incidences = 0
        for v in members:
            for w in graph[v]:
                if undirected(v, w) in cut:
                    continue
                incidences += 1
                if w not in visited:
                    visited.add(w)
                    members.append(w)
        if incidences:
            yield members, incidences // 2 - len(members) + 1


def allocations(components):
    """Iterate the product of component choices using only one choice per component."""
    if not components:
        yield set()
        return
    choices = [None] * len(components)
    iterators = [combinations(*components[0])]
    while iterators:
        depth = len(iterators) - 1
        choice = next(iterators[-1], None)
        if choice is None:
            iterators.pop()
        else:
            choices[depth] = choice
            if depth + 1 == len(components):
                yield {v for row in choices for v in row}
            else:
                iterators.append(combinations(*components[depth + 1]))


def class_orientation(edges, accepts):
    """Return the first accepted orientation, testing no cycle basis."""
    graph = adjacency(edges)
    components = [(sorted(vertices), rank)
                  for vertices, rank in cyclic_components(graph, bridges(graph))]
    root_edges = sorted(edges)
    for reticulations in allocations(components):
        for root_edge in root_edges:
            state = force_orientation(edges, root_edge, reticulations)
            if state is not None and accepts(*state):
                return state
    return None


def graph_from_adjacency(graph):
    return {undirected(a, b) for a, neighbors in graph.items() for b in neighbors}


def rooted_shape(graph, v, base):
    """Return the rooted canonical shape and number of descendant leaves."""
    todo = [(v, base)]
    children = {}
    for vertex, parent in todo:
        children[vertex] = [w for w in graph[vertex] if w != parent]
        if not all(w not in children for w in children[vertex]):
            raise ValueError("An encoding branch is not a tree")
        todo.extend((w, vertex) for w in children[vertex])
    counts = {}
    shapes = {}
    for vertex, _ in reversed(todo):
        branches = children[vertex]
        counts[vertex] = sum(counts[w] for w in branches) if branches else 1
        if counts[vertex] <= 5:
            shapes[vertex] = shape(*(shapes[w] for w in branches))
    return v, children, counts, shapes


def shape(*trees):
    return "(" + "".join(sorted(trees)) + ")"


TIP = shape()
CHERRY = shape(TIP, TIP)
CATERPILLAR = shape(CHERRY, TIP)
SHAPES = (shape(CHERRY, CHERRY), shape(CATERPILLAR, TIP))
END = shape(CHERRY, CATERPILLAR)


def decode_payload(graph, p, base, m):
    v, children, counts, shapes = rooted_shape(graph, p, base)
    pairs = tuple(combinations(range(m), 2))
    data = set()
    for pair in pairs:
        if len(children[v]) != 2:
            raise ValueError("Invalid graph payload")
        small, large = sorted(children[v], key=counts.__getitem__)
        if counts[small] != 4 or counts[large] < 5 or shapes[small] not in SHAPES:
            raise ValueError("Invalid graph payload")
        if shapes[small] == SHAPES[1]:
            data.add(pair)
        v = large
    if shapes.get(v) != END:
        raise ValueError("Invalid graph payload ending")
    return data


def selector_pattern(graph, edge_set):
    """Decode ordered cycles, the distinguished root edge, and the stored graph."""
    cut = bridges(graph)
    components = list(cyclic_components(graph, cut))
    if any(rank != 1 for _, rank in components):
        raise ValueError("Each nontrivial component must be a cycle")
    pieces = [set(vertices) for vertices, _ in components]
    part = {v: i for i, vertices in enumerate(pieces) for v in vertices}
    k = len(pieces)
    if k < 2 or len({len(piece) for piece in pieces}) != 1:
        raise ValueError("Expected at least two same-sized selector cycles")
    m = len(pieces[0]) - 2
    if m < 2:
        raise ValueError("Selectors need two or more options")
    joins = [[] for _ in pieces]
    payloads, cherries = [], []
    for u, v in cut:
        for inside, outside in ((u, v), (v, u)):
            if inside not in part:
                continue
            i = part[inside]
            if outside in part:
                joins[i].append((part[outside], inside, outside))
            elif len(graph[outside]) != 1:
                _, _, _, shapes = rooted_shape(graph, outside, inside)
                if shapes.get(outside) == CHERRY:
                    cherries.append((i, inside, outside))
                else:
                    payloads.append((i, inside, outside))
    if len(payloads) != 1 or len(cherries) != 1:
        raise ValueError("Expected one graph payload and a terminal cherry")
    first, entry, payload = payloads[0]
    last, final_port, _ = cherries[0]
    if first == last or any(len(row) != (1 if i in {first, last} else 2)
                            for i, row in enumerate(joins)):
        raise ValueError("Selector cycles must form a path")
    root_edge = undirected(entry, payload)
    data = decode_payload(graph, payload, entry, m)
    visited = set()
    options = []
    current = first
    while current not in visited:
        visited.add(current)
        ahead = [(i, source, dest) for i, source, dest in joins[current] if i not in visited]
        if ahead:
            (following, exit_port, next_entry), = ahead
        else:
            if current != last:
                raise ValueError("The path does not end at the terminal cherry")
            exit_port = final_port
        if entry == exit_port or undirected(entry, exit_port) not in edge_set:
            raise ValueError("The entry and exit of a selector must be adjacent")
        level_options = []
        previous, vertex = exit_port, entry
        while vertex != exit_port:
            (following_vertex,) = (w for w in graph[vertex]
                                   if w in pieces[current] and w != previous)
            previous, vertex = vertex, following_vertex
            if vertex != exit_port:
                (pendant,) = (w for w in graph[vertex] if w not in pieces[current])
                if len(graph[pendant]) != 1:
                    raise ValueError("An option must have one leaf")
                level_options.append(vertex)
        options.append(level_options)
        if not ahead:
            break
        current, entry = following, next_entry
    if len(options) != k:
        raise ValueError("The selector path must visit every selector")
    return root_edge, data, options


def clique_selector_accepts(root, arcs):
    graph = adjacency(set(undirected(a, b) for a, b in arcs))
    if len(graph[root]) != 2 or any(len(row) not in {1, 3} for v, row in graph.items() if v != root):
        return False
    a, b = graph.pop(root)
    graph[a].remove(root)
    graph[b].remove(root)
    graph[a].add(b)
    graph[b].add(a)
    try:
        root_edge, edges, options = selector_pattern(graph, graph_from_adjacency(graph))
    except ValueError:
        return False
    if root_edge != undirected(a, b):
        return False
    indegree = {v: 0 for v in graph}
    for u, v in arcs:
        indegree[v] += 1
    found = [[i for i, v in enumerate(row) if indegree[v] == 2] for row in options]
    if any(len(row) != 1 for row in found):
        return False
    selected = [row[0] for row in found]
    return all(undirected(a, b) in edges for a, b in combinations(selected, 2))


def selector_network(m, k, input_edges):
    edges, counter = set(), 0

    def node():
        nonlocal counter
        v = counter
        counter += 1
        return v

    def link(a, b):
        edges.add(undirected(a, b))

    def cherry():
        r = node()
        link(r, node())
        link(r, node())
        return r

    def caterpillar():
        r = node()
        link(r, cherry())
        link(r, node())
        return r

    def marker(bit):
        r = node()
        if bit:
            link(r, caterpillar())
            link(r, node())
        else:
            link(r, cherry())
            link(r, cherry())
        return r

    root = node()
    link(root, cherry())
    link(root, caterpillar())
    for e in reversed(tuple(combinations(range(m), 2))):
        new = node()
        link(new, root)
        link(new, marker(e in input_edges))
        root = new
    payload = root
    options = []
    for i in range(k):
        entry, exit_port = node(), node()
        if i == 0:
            root_edge = undirected(payload, entry)
        link(payload, entry)
        link(entry, exit_port)
        row = [node() for _ in range(m)]
        for option in row:
            link(option, node())
        route = [entry, *row, exit_port]
        for a, b in zip(route, route[1:]):
            link(a, b)
        options.append(row)
        payload = exit_port
    link(payload, cherry())
    return edges, root_edge, options


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("example", type=Path)
    args = parser.parse_args()
    data = json.loads(args.example.read_text())
    normalized = {undirected(a, b) for a, b in data["edges"]}
    graph, _, options = selector_network(data["vertices"], data["clique_size"], normalized)
    state = class_orientation(graph, clique_selector_accepts)
    choice = None
    if state is not None:
        indegree = {v: 0 for v in adjacency(graph)}
        for _, v in state[1]:
            indegree[v] += 1
        choice = [next(i for i, v in enumerate(row) if indegree[v] == 2) for row in options]
    print(json.dumps({"selected_vertices": choice, "network_edges": len(graph)}))


if __name__ == "__main__":
    main()
