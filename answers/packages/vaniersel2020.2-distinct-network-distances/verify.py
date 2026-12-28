"""Independently enumerate literal graph paths in the four-letter family."""

from collections import Counter, defaultdict
from itertools import combinations, product
from math import comb


def network(word):
    graph = defaultdict(set)

    def link(x, y):
        graph[x].add(y)
        graph[y].add(x)

    buds = [("bud", i) for i in range(len(word))]
    leaves = ["left", *buds, "right"]
    previous = leaves[0]
    for i, letter in enumerate(word):
        left, bud, right = 2, 3, 4
        if letter == 0:
            edges = list(product((0, 1), (left, bud, right)))
        else:
            a, b, c = [(left, bud, right), (bud, right, left), (left, right, bud)][letter - 1]
            edges = [(0, 1), (0, c), (c, 1), (0, a), (a, b), (b, 1)]
        for u, v in edges:
            link((i, u), (i, v))
        link(previous, (i, left))
        link((i, bud), buds[i])
        previous = (i, right)
    link(previous, leaves[-1])
    return graph, leaves


def histogram(graph, start, target):
    counts = Counter()
    visited = {start}

    def walk(vertex, depth):
        if vertex == target:
            counts[depth] += 1
            return
        for neighbor in graph[vertex] - visited:
            visited.add(neighbor)
            walk(neighbor, depth + 1)
            visited.remove(neighbor)

    walk(start, 0)
    return counts


def check_bridges(graph, leaves):
    taxa = set(leaves)
    assert all(len(neighbors) == (1 if u in taxa else 3) for u, neighbors in graph.items())
    bridges = set()
    splits = set()
    examined = set()
    for u in graph:
        for v in graph[u]:
            edge = frozenset((u, v))
            if edge in examined:
                continue
            examined.add(edge)
            seen = {u}
            stack = [u]
            while stack:
                x = stack.pop()
                for y in graph[x] - seen:
                    if frozenset((x, y)) != edge:
                        seen.add(y)
                        stack.append(y)
            if v not in seen:
                part = frozenset(taxa & seen)
                split = frozenset((part, frozenset(taxa - part)))
                assert 0 < len(part) < len(taxa) and split not in splits
                splits.add(split)
                bridges.add(edge)
    remaining = set(graph)
    while remaining:
        component = {remaining.pop()}
        stack = list(component)
        while stack:
            x = stack.pop()
            for y in graph[x] & remaining:
                if frozenset((x, y)) not in bridges:
                    component.add(y)
                    remaining.remove(y)
                    stack.append(y)
        if len(component) > 1:
            internal = sum(len(graph[x] & component) for x in component)
            assert len(component) == 5 and internal == 12
            assert sum(len(graph[x] - component) for x in component) == 3


def decode(left_row, right_row):
    letters = []
    lookup = {(2, 0): 0, (1, 0): 1, (2, -1): 2, (2, 1): 3}
    # Entries in near start at the current left port, without its incoming bridge.
    near = [x - 1 for x in left_row[1:]]
    for i, to_right in enumerate(right_row[1:-1]):
        left_bud = near[i] - 1
        difference = to_right - near[-1] - 1
        letter = lookup[left_bud, difference]
        letters.append(letter)
        left_right = 1 if letter == 3 else 2
        for j in range(i + 1, len(near)):
            near[j] -= left_right + 1
    return tuple(letters)


def main():
    total = 0
    for n in range(5):
        shared = None
        distinct = set()
        for word in product(range(4), repeat=n):
            graph, leaves = network(word)
            check_bridges(graph, leaves)
            low = [[0] * len(leaves) for _ in leaves]
            upper = []
            for i, j in combinations(range(len(leaves)), 2):
                counts = histogram(graph, leaves[i], leaves[j])
                low[i][j] = low[j][i] = min(counts)
                upper.append(max(counts))
                if i == 0 and j == n + 1 and word == (0,) * n:
                    expected = {3*n + 1 + 2*r: 2**n * comb(n, r) for r in range(n+1)}
                    assert counts == expected
            if shared is None:
                shared = upper
            assert upper == shared
            assert decode(low[0], low[-1]) == word
            distinct.add((tuple(low[0]), tuple(low[-1])))
        assert len(distinct) == 4**n
        print(f"{n} blobs: {len(distinct)} distinct two-row records, one maximum matrix")
        total += len(distinct)
    print(f"Checked all paths, degrees and bridge splits on {total} labelled networks.")


if __name__ == "__main__":
    main()
