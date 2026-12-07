"""Independent quartet oracle by spanning-tree distances on explicit graphs."""

from collections import deque
from itertools import combinations, permutations

from check import accepts, arrangements, canonical, profile


def edge(a, b):
    return tuple(sorted((a, b)))


def graph_of_theta(sides):
    if sum(not side for side in sides) > 1:
        raise ValueError("parallel edges between the two poles")
    edges = set()
    for side in sides:
        path = (100, *(200 + label for label in side), 101)
        edges.update(edge(a, b) for a, b in zip(path, path[1:]))
        edges.update(edge(label, 200 + label) for label in side)
    return edges


def diamond(edges, bridge):
    a, b = bridge
    first = max(vertex for pair in edges for vertex in pair) + 1
    p, q, u, v = range(first, first + 4)
    replacement = {(p, u), (p, v), (q, u), (q, v), (u, v), edge(a, p), edge(b, q)}
    return (edges - {bridge}) | replacement


def distances(graph, start):
    distance = {start: 0}
    pending = deque([start])
    while pending:
        vertex = pending.popleft()
        for neighbor in graph[vertex]:
            if neighbor not in distance:
                distance[neighbor] = distance[vertex] + 1
                pending.append(neighbor)
    return distance


def spanning_profile(edges, labels):
    vertices = sorted({v for e in edges for v in e})
    omitted = len(edges) - len(vertices) + 1
    answer = dict.fromkeys(combinations(labels, 4), 0)
    for deleted in combinations(edges, omitted):
        graph = {v: [] for v in vertices}
        for a, b in edges.difference(deleted):
            graph[a].append(b)
            graph[b].append(a)
        if len(distances(graph, vertices[0])) != len(vertices):
            continue
        d = {label: distances(graph, label) for label in labels}
        for a, b, c, e in answer:
            sums = (d[a][b] + d[c][e], d[a][c] + d[b][e], d[a][e] + d[b][c])
            assert sums.count(max(sums)) == 2
            answer[a, b, c, e] |= 1 << sums.index(min(sums))
    return answer


def model_checks():
    anchors = ((0, 1), (2, 3), (4, 5))
    expected = profile(anchors)
    accepted = set()
    for shape in arrangements(6):
        if sum(not side for side in shape) > 1:
            continue
        exact = spanning_profile(graph_of_theta(shape), list(range(6)))
        assert exact == profile(shape)
        if all(exact[cell] & mask == mask for cell, mask in expected.items()):
            accepted.add(shape)
    assert accepted == {canonical(anchors)}

    insertion = ((0, 6, 1), (2, 3), (4, 5))
    template = profile(insertion)
    successful = []
    for index, side in enumerate(anchors):
        for position in range(len(side) + 1):
            arms = list(anchors)
            arms[index] = side[:position] + (6,) + side[position:]
            exact = spanning_profile(graph_of_theta(arms), list(range(7)))
            assert exact == profile(arms)
            if all(exact[cell] & mask == mask for cell, mask in template.items()):
                successful.append(tuple(arms))
    assert successful == [insertion]

    regression = (
        ({(0, 10), (1, 10), (10, 11), (2, 11), (3, 11)}, list(range(4)), (10, 11)),
        (graph_of_theta(anchors), list(range(6)), (0, 200)),
    )
    for edges, labels, bridge in regression:
        exact = spanning_profile(edges, labels)
        augmented = diamond(edges, bridge)
        assert spanning_profile(augmented, labels) == exact
        leaf = labels[0]
        pendant = next(e for e in augmented if leaf in e)
        assert spanning_profile(diamond(augmented, pendant), labels) == exact


def five_variable_orders():
    labels = (6, 7, 8, 9, 10)
    for order in permutations(labels[1:]):
        circular = (labels[0], *order)
        theta = ((0, *circular, 1), (2, 3), (4, 5))
        graph = spanning_profile(graph_of_theta(theta), list(range(11)))
        for a, b, c, d in combinations(labels, 4):
            restricted = tuple(x for x in circular if x in (a, b, c, d))
            partner = restricted[(restricted.index(a) + 2) % 4]
            assert graph[a, b, c, d] == 7 ^ (1 << (b, c, d).index(partner))
        for x, y in combinations(labels, 2):
            assert graph[2, 4, x, y] & 2
            assert accepts(theta, {(x, 2, y, 4): 1})


if __name__ == "__main__":
    model_checks()
    five_variable_orders()
    print("Spanning-tree quartet, diamond transport and circular-order checks passed.")
