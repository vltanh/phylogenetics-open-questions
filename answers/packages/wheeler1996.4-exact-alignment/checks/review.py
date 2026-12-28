#!/usr/bin/env python3
"""Independent finite checks for the synthetic direct-optimization comparison."""

from collections import Counter, defaultdict
from functools import cache
from heapq import heappop, heappush
from itertools import combinations, product

from verify import ALIGNMENT, SEQUENCES


GAP = frozenset("-")
ALPHABET = "ACGT-"


def pairing(a, b):
    common = a & b
    return (0, common) if common else (1, a | b)


@cache
def trace_profiles(left, right):
    """Recover locally optimal outputs in two passes through a finite edit lattice."""
    m, n = len(left), len(right)

    def moves(i, j):
        if i < m:
            yield i + 1, j, *pairing(left[i], GAP)
        if j < n:
            yield i, j + 1, *pairing(GAP, right[j])
        if i < m and j < n:
            yield i + 1, j + 1, *pairing(left[i], right[j])

    distance = {(0, 0): 0}
    incoming = defaultdict(list)
    for i, j in product(range(m + 1), range(n + 1)):
        for p, q, edge, column in moves(i, j):
            candidate = distance[i, j] + edge
            if candidate < distance.get((p, q), float("inf")):
                distance[p, q] = candidate
                incoming[p, q].clear()
            if candidate == distance[p, q]:
                incoming[p, q].append((i, j, column))

    @cache
    def profiles(i, j):
        if i == 0 and j == 0:
            return {()}
        return {
            pre if column == GAP else pre + (column,)
            for p, q, column in incoming[i, j]
            for pre in profiles(p, q)
        }

    return distance[m, n], profiles(m, n)


@cache
def scores(root):
    if isinstance(root, int):
        return {(tuple(map(frozenset, SEQUENCES[root])), 0)}
    return {
        (median, cost_left + cost_right + cost)
        for (left, cost_left), (right, cost_right) in product(scores(root[0]), scores(root[1]))
        for cost, outputs in [trace_profiles(left, right)]
        for median in outputs
    }


def edge_rootings(a, b, c, d):
    adjacency = {a: (4,), b: (4,), 4: (a, b, 5), c: (5,), d: (5,), 5: (c, d, 4)}

    def below(n, parent):
        children = [below(v, n) for v in adjacency[n] if v != parent]
        return tuple(children) if children else n

    return [(below(x, y), below(y, x))
            for x, neighbors in adjacency.items() for y in neighbors if x < y]


def minimum_alignment(sequences, column_score):
    """Shortest paths in the acyclic lattice of consumed prefixes."""
    start = (0,) * len(sequences)
    end = tuple(map(len, sequences))
    distances = {start: 0}
    counts = {start: 1}
    queue = [(0, 0, start)]
    while queue:
        score, rank, state = heappop(queue)
        if score != distances[state]:
            continue
        if state == end:
            return score, counts[state]
        available = tuple(i for i, (p, size) in enumerate(zip(state, end)) if p < size)
        for k in range(1, len(available) + 1):
            for subset in combinations(available, k):
                following = tuple(p + (i in subset) for i, p in enumerate(state))
                column = tuple(seq[p] if i in subset else "-"
                               for i, (seq, p) in enumerate(zip(sequences, state)))
                candidate = score + column_score(column)
                old = distances.get(following, float("inf"))
                if candidate < old:
                    distances[following] = candidate
                    counts[following] = counts[state]
                    heappush(queue, (candidate, rank + k, following))
                elif candidate == old:
                    counts[following] += counts[state]
    raise AssertionError("The final prefix vector is reachable")


def static_score(tree, column):
    edges = []

    def path(node):
        if isinstance(node, int):
            return node
        a, b = map(path, node)
        parent = len(column) + len(edges) // 2
        edges.extend(((parent, a), (parent, b)))
        return parent

    path(tree)
    return min(sum(assign[a] != assign[b] for a, b in edges)
               for internal in product(ALPHABET, repeat=len(edges) // 2)
               for assign in [column + internal])


@cache
def sp(column):
    return sum(a != b for a, b in combinations(column, 2))


if __name__ == "__main__":
    for a, b, c in ((0, 1, 2), (1, 0, 2), (2, 0, 1)):
        assert {value for _, value in scores((a, (b, c)))} == {16}

    splits = ((0, 1, 2, 3), (0, 2, 1, 3), (0, 3, 1, 2))
    distributions = []
    for split in splits:
        values = Counter(min(value for _, value in scores(t)) for t in edge_rootings(*split))
        distributions.append(values)
    assert distributions == [{18: 3, 19: 2}, {18: 3, 19: 2}, {17: 5}]

    for k, tree, expected in [(3, (0, (1, 2)), (30, 1, 15)),
                              (4, ((0, 3), (1, 2)), (51, 6, 16))]:
        columns = tuple(zip(*ALIGNMENT[:k]))
        parsimony = cache(lambda column: static_score(tree, column))
        value, paths = minimum_alignment(SEQUENCES[:k], sp)
        assert (value, paths) == expected[:2]
        assert sum(sp(col) for col in columns) == value
        assert minimum_alignment(SEQUENCES[:k], parsimony)[0] == expected[2]
        assert sum(parsimony(col) for col in columns) == expected[2]
    print("Independent ordered traces, edge rootings, and alignment minima passed")
