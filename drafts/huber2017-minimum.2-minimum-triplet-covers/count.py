"""Count minimum triplet covers of an unrooted, binary, leaf-labelled tree."""

import json
import sys
from collections import deque
from functools import cache
from itertools import combinations, product


class Tree:
    """The outer list roots the input at any internal vertex of degree three."""

    def __init__(self, tree):
        self.graph = []
        self.leaves = {}

        def visit(node, parent=None):
            vertex = len(self.graph)
            self.graph.append([])
            if parent is not None:
                self.graph[parent].append(vertex)
                self.graph[vertex].append(parent)
            if isinstance(node, str):
                if node in self.leaves or parent is None:
                    raise ValueError("expected distinct leaf labels and an internal root")
                self.leaves[node] = vertex
            else:
                degree = 3 if parent is None else 2
                if not isinstance(node, (list, tuple)) or len(node) != degree:
                    raise ValueError(f"expected a list of {degree} children")
                for child in node:
                    visit(child, vertex)

        visit(tree)
        self.labels = sorted(self.leaves)
        self.vertices = [self.leaves[label] for label in self.labels]
        self.full = (1 << len(self.vertices)) - 1
        distances = []
        for source in self.vertices:
            dist = [-1] * len(self.graph)
            dist[source] = 0
            queue = deque([source])
            while queue:
                vertex = queue.popleft()
                for neighbor in self.graph[vertex]:
                    if dist[neighbor] == -1:
                        dist[neighbor] = dist[vertex] + 1
                        queue.append(neighbor)
            distances.append(dist)
        # The median is the unique minimizer of the sum of three distances.
        self.medians = {
            (a, b, c): min(
                range(len(self.graph)),
                key=lambda v: distances[a][v] + distances[b][v] + distances[c][v],
            )
            for a, b, c in combinations(range(len(self.vertices)), 3)
        }

    def median(self, a, b, c):
        return self.medians[tuple(sorted((a, b, c)))]

    def cherry(self):
        return next(
            (a, b)
            for a, b in combinations(range(len(self.vertices)), 2)
            if self.graph[self.vertices[a]] == self.graph[self.vertices[b]]
        )


def members(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def cover_count(tree):
    """Use the tripod recurrence from the paper. Subsets are integer bit masks."""
    @cache
    def blocks(a, b, x):
        pairs = ((a, b), (a, x), (b, x))
        center = tree.median(a, b, x)
        groups = {}
        endpoints = (1 << a) | (1 << b) | (1 << x)
        for leaf in members(tree.full ^ endpoints):
            medians = [tree.median(i, j, leaf) for i, j in pairs]
            choices = tuple(i for i, v in enumerate(medians) if v != center)
            attachment = medians[choices[0]]
            group = (attachment, choices)
            groups[group] = groups.get(group, 0) | (1 << leaf)
        return tuple((mask, choices) for (_, choices), mask in groups.items())

    @cache
    def rooted(subset, a, b):
        others = subset ^ (1 << a) ^ (1 << b)
        if others == 0:
            return 1
        mark = others & -others
        total = 0
        for x in members(others):
            groups = []
            for mask, choices in blocks(a, b, x):
                present = mask & subset
                if present:
                    # The marked leaf must be below the selected root triangle.
                    targets = tuple(i for i in choices if i or not (present & mark))
                    groups.append((present, targets))
            pairs = ((a, b), tuple(sorted((a, x))), tuple(sorted((b, x))))
            for assignment in product(*(targets for _, targets in groups)):
                sets = [(1 << i) | (1 << j) for i, j in pairs]
                for (present, _), target in zip(groups, assignment):
                    sets[target] |= present
                ways = 1
                for child, (i, j) in zip(sets, pairs):
                    ways *= rooted(child, i, j)
                total += ways
        return total

    result = rooted(tree.full, *tree.cherry())
    rooted.cache_clear()
    blocks.cache_clear()
    return result


if __name__ == "__main__":
    try:
        print(cover_count(Tree(json.load(sys.stdin))))
    except ValueError as error:
        sys.exit(str(error))
