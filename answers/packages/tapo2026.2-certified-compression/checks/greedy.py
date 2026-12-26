"""Greedy balanced minimum evolution with certified compressed split averages."""

from argparse import ArgumentParser
from fractions import Fraction as Q
from itertools import combinations
import json


def split_edges(tree):
    """The current edge order, with the tip labelled zero used as outgroup."""
    stack = [(0, tree[0][0])]
    result = []
    while stack:
        u, v = stack.pop()
        result.append((u, v))
        stack.extend((v, w) for w in reversed(tree[v]) if w != u)
    return result


def side_means(tree, edges, leaf_vector):
    values = {}
    root = edges[0][0]

    def mean(u, v):
        options = [w for w in tree[u] if w != v]
        if not options:
            return leaf_vector[u]
        a, b = options
        return tuple((x + y) / 2 for x, y in zip(values[a, u], values[b, u], strict=True))

    for u, v in reversed(edges):
        values[v, u] = mean(v, u)
    for u, v in edges:
        values[u, v] = leaf_vector[root] if u == root else mean(u, v)
    return values


def differences(tree, root):
    distance = {root: 0}
    queue = [root]
    for u in queue:
        for v in tree[u]:
            if v not in distance:
                distance[v] = distance[u] + 1
                queue.append(v)
    return distance


def edge_separations(tree, edges, selected):
    u, v = selected
    distances = differences(tree, u), differences(tree, v)
    return {
        edge: 0 if edge == selected else 1 + min(d[s] for d in distances for s in edge)
        for edge in edges
    }


def exact_cross(tree, edges, distance, taxa):
    totals = {edge: Q(0) for edge in edges}
    for leaf in range(taxa):
        direction = side_means(tree, edges, [(distance[leaf][i],) for i in range(taxa)])
        path = differences(tree, leaf)
        for u, v in edges:
            if path[u] < path[v]:
                totals[u, v] += direction[v, u][0] / (1 << path[u])
    return totals


def select(tree, distance, taxon, features, factors, offsets, span):
    """Score one insertion, with an exact fallback when the margin test fails."""
    edges = split_edges(tree)
    mean = side_means(tree, edges, [
        (distance[taxon][i], offsets[i], *features[i]) for i in range(taxon)
    ])
    scores = {}
    for u, v in edges:
        d1, a, *left = mean[u, v]
        d2, b, *right = mean[v, u]
        cross = a + b + sum(c*x*y for c, x, y in zip(factors, left, right, strict=True))
        scores[u, v] = (d1 + d2 - cross) / 2
    selected = min(edges, key=scores.__getitem__)
    rank = {edge: index for index, edge in enumerate(edges)}
    separation = edge_separations(tree, edges, selected)
    for edge in edges:
        if edge == selected:
            continue
        gap = scores[edge] - scores[selected]
        bound = span * (1 - Q(1, 1 << separation[edge])) / 2
        if gap < bound or (gap == bound and rank[edge] < rank[selected]):
            cross = exact_cross(tree, edges, distance, taxon)
            return min(edges, key=lambda e: mean[e][0] + mean[e[::-1]][0] - cross[e]), False
    return selected, True


def insert(tree, edge, taxon):
    u, v = edge
    link = 1 + max(-node for node in tree)
    link = -link
    tree[u][tree[u].index(v)] = link
    tree[v][tree[v].index(u)] = link
    tree[link] = [u, v, taxon]
    tree[taxon] = [link]


def residual_span(distance, features, factors, offsets):
    low = high = None
    for i, j in combinations(range(len(distance)), 2):
        value = distance[i][j] - offsets[i] - offsets[j] - sum(
            c*x*y for c, x, y in zip(factors, features[i], features[j], strict=True)
        )
        low = value if low is None else min(low, value)
        high = value if high is None else max(high, value)
    return high - low


def reconstruct(distance, features, factors, offsets):
    taxa = len(distance)
    if taxa < 3 or any(len(row) != taxa for row in distance):
        raise ValueError("Expected a square distance matrix for at least three taxa")
    if any(distance[i][j] != distance[j][i] for i, j in combinations(range(taxa), 2)):
        raise ValueError("Distances must be symmetric")
    if len(features) != taxa or len(offsets) != taxa or any(len(x) != len(factors) for x in features):
        raise ValueError("Give one feature vector and row offset per taxon")
    span = residual_span(distance, features, factors, offsets)
    tree = {-1: [0, 1, 2], 0: [-1], 1: [-1], 2: [-1]}
    trace = []
    for taxon in range(3, taxa):
        edge, certified = select(tree, distance, taxon, features, factors, offsets, span)
        trace.append({"edge": edge, "compressed": certified})
        insert(tree, edge, taxon)
    return tree, trace, span


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("input", help="JSON file with distances and an optional symmetric factor")
    args = parser.parse_args()
    with open(args.input, encoding="utf-8") as stream:
        data = json.load(stream)
    distance = [tuple(map(Q, row)) for row in data["distance"]]
    features = [tuple(map(Q, row)) for row in data.get("features", [[] for _ in distance])]
    factors = tuple(map(Q, data.get("factors", [])))
    offsets = tuple(map(Q, data.get("offsets", [0 for _ in distance])))
    tree, trace, span = reconstruct(distance, features, factors, offsets)
    print(json.dumps({"edges": split_edges(tree), "insertion_trace": trace,
                      "residual_span": str(span)}))


if __name__ == "__main__":
    main()
