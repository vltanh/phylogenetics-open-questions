"""Signed vertex deletion by iterative compression and integral cut."""

from collections import defaultdict, deque
from itertools import product


def coloring(graph, nodes):
    color = {}
    for start in nodes:
        if start in color:
            continue
        color[start] = 0
        stack = [start]
        while stack:
            u = stack.pop()
            for v, sign in graph[u]:
                if v not in nodes:
                    continue
                target = color[u] ^ sign
                if v not in color:
                    color[v] = target
                    stack.append(v)
                elif color[v] != target:
                    return None
    return color


def separate(graph, free, allowed, demands, budget):
    """Find a vertex cut using capped integral augmentations."""
    source, sink = object(), object()
    net = defaultdict(dict)
    big = budget+1

    def arc(u, v, cap):
        net[u][v] = cap
        net[v].setdefault(u, 0)

    for x in free:
        arc((x, 0), (x, 1), 1 if x in allowed else big)
        for y, _ in graph[x]:
            if y in free:
                arc((x, 1), (y, 0), big)
    for x, bit in demands:
        if bit == 0:
            arc(source, (x, 0), big)
        else:
            arc((x, 1), sink, big)

    for _ in range(budget+1):
        parent = {source: None}
        queue = deque([source])
        while queue and sink not in parent:
            x = queue.popleft()
            for y, cap in net[x].items():
                if cap > 0 and y not in parent:
                    queue.append(y)
                    parent[y] = x
        if sink not in parent:
            return {x for x in free if (x, 0) in parent and (x, 1) not in parent}
        y = sink
        while y != source:
            x = parent[y]
            net[x][y] -= 1
            net[y][x] += 1
            y = x
    return None


def compress(graph, nodes, allowed, old, budget):
    free = nodes - old
    base = coloring(graph, free)
    assert base is not None
    for choices in product((-1, 0, 1), repeat=len(old)):
        labels = dict(zip(old, choices))
        drop = {x for x in old if labels[x] < 0}
        if len(drop) > budget:
            continue
        kept = old - drop
        if any(labels[x] ^ labels[y] != e
               for x in kept for y, e in graph[x] if y in kept):
            continue
        demands = {(y, base[y] ^ e ^ labels[x])
                   for x in kept for y, e in graph[x] if y in free}
        cut = separate(graph, free, allowed, demands, budget-len(drop))
        if cut is not None:
            return drop | cut
    return None


def delete(edges, allowed, budget):
    graph = defaultdict(list)
    for u, v, sign in edges:
        graph[u].append((v, sign))
        graph[v].append((u, sign))
    allowed = set(allowed) & set(graph)
    nodes = set(graph) - allowed
    if coloring(graph, nodes) is None:
        return None
    drop = set()
    for x in sorted(allowed):
        nodes.add(x)
        if coloring(graph, nodes-drop) is not None:
            continue
        drop.add(x)
        if len(drop) > budget:
            drop = compress(graph, nodes, allowed, drop, budget)
            if drop is None:
                return None
    assert len(drop) <= budget and drop <= allowed and coloring(graph, nodes-drop) is not None
    return drop
