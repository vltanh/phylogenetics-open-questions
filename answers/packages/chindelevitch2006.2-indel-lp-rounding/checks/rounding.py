"""Deterministic rounding and independent objective evaluation for indel parsimony."""

from fractions import Fraction
from itertools import pairwise


def adjacency(edges):
    graph = [[] for _ in range(1 + max((max(edge) for edge in edges), default=0))]
    for index, (a, b) in enumerate(edges):
        graph[a].append((b, index))
        graph[b].append((a, index))
    return graph


def explore(graph, start, blocked=frozenset()):
    parent = {start: (None, None)}
    todo = [start]
    while todo:
        a = todo.pop()
        for b, edge in graph[a]:
            if b not in parent and edge not in blocked:
                parent[b] = (a, edge)
                todo.append(b)
    return parent


def route(parents, target):
    index_set = set()
    while parents[target][0] is not None:
        target, edge = parents[target]
        index_set.add(edge)
    return index_set


def score(edges, columns, costs):
    """Nonnegative affine cost, ignoring two all-ones sentinels."""
    total = 0
    for (a, b), (length_01, open_01, length_10, open_10) in zip(edges, costs):
        seen = set()
        for col in columns:
            state = (col[a], col[b])
            if state == (1, 1):
                seen.clear()
            elif state in ((0, 1), (1, 0)):
                length, opening = (length_01, open_01) if state == (0, 1) else (length_10, open_10)
                total += length + (opening if state not in seen else 0)
                seen.add(state)
    return total


def threshold_round(edges, leaves, columns, costs, x):
    """Round feasible [0,1] vertex data, with columns stored site first."""
    graph = adjacency(edges)
    thresholds = {1} | {value for col in x for value in col if value > 0}
    best = None
    for level in sorted(thresholds):
        candidate = []
        for terminal_col, x_col in zip(columns, x):
            present = [v for v, bit in zip(leaves, terminal_col) if bit]
            blocked = {j for j, (a, b) in enumerate(edges)
                       if x_col[a] < level or x_col[b] < level}
            reach = explore(graph, present[0], blocked) if present else set()
            candidate.append(tuple(int(v in reach) for v in range(len(graph))))
        value = score(edges, candidate, costs)
        if best is None or value < best[0]:
            best = value, candidate
    return best


def cover_round(edges, leaves, columns, costs):
    """Encode and round by weighted greedy set cover for symmetric affine costs."""
    graph = adjacency(edges)
    anchors = [[-1] for _ in edges]
    demand_paths = {}
    roots = []
    for i, bits in enumerate(columns):
        ones = [v for v, bit in zip(leaves, bits) if bit]
        roots.append(ones[0] if ones else None)
        if not ones:
            continue
        paths = explore(graph, ones[0])
        hull = set().union(*(route(paths, leaf) for leaf in ones))
        for j in hull:
            anchors[j].append(i)
        for v, bit in zip(leaves, bits):
            if not bit:
                demand_paths[i, v] = route(paths, v)

    demands_at_edge = [set() for _ in edges]
    for demand, path in demand_paths.items():
        for j in path:
            demands_at_edge[j].add(demand)
    candidates = []
    for j, (a, b, c, d) in enumerate(costs):
        if a != c or b != d:
            raise ValueError("Cover rounding expects symmetric affine costs")
        for left, right in pairwise(anchors[j] + [len(columns)]):
            size = right - left - 1
            if not size:
                continue
            hits = {demand for demand in demands_at_edge[j] if left < demand[0] < right}
            if a * a * size <= b * b:
                candidates.append((j, range(left+1, right), 2*b + size*a, hits))
            else:
                for i in range(left+1, right):
                    candidates.append((j, range(i, i+1), a + b,
                                       {demand for demand in hits if demand[0] == i}))

    blocks = [set() for _ in columns]
    left = set(demand_paths)
    price_paid = 0
    while left:
        hits, choice = min(
            ((hits & left, (j, dates, price)) for j, dates, price, hits in candidates
             if hits & left),
            key=lambda item: Fraction(item[1][2]) / len(item[0]),
        )
        left -= hits
        j, dates, price = choice
        price_paid += price
        for i in dates:
            blocks[i].add(j)
    candidate = []
    for root, disabled in zip(roots, blocks):
        reach = explore(graph, root, disabled) if root is not None else set()
        candidate.append(tuple(int(v in reach) for v in range(len(graph))))
    return score(edges, candidate, costs), price_paid, candidate
