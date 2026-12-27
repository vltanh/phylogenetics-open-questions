"""Decode compact multisets by recovering one column of the path matrix at a time."""

from collections import Counter
from dataclasses import dataclass

from encoding import encode


@dataclass(frozen=True)
class Compact:
    leaves: tuple
    weight: int
    outside: bool


def compact(graph, labels, *, root_bits=True):
    """Keep leaf counts, the indegree-weighted path count and optional root incidence."""
    return Counter(Compact(row.leaves, row.weighted_paths, row.root_child)
                   for row in encode(graph, labels, root_bits=root_bits).elements())


def peel(rows, labels, *, root_bits=True):
    """Recover a promised compact encoding. Arbitrary hashable labels are allowed."""
    labels = tuple(labels)
    rows = list(rows.elements())
    if not rows or not labels or len(set(labels)) != len(labels):
        raise ValueError("expected a nonempty network and distinct labels")
    if any(len(row.leaves) != len(labels) or any(i < 0 for i in row.leaves)
           or row.weight < 0 or (row.outside and not root_bits) for row in rows):
        raise ValueError("invalid compact coordinates")
    vertices = range(len(rows))
    root = max(vertices, key=lambda x: sum(rows[x].leaves))
    tips = {}
    for x, row in enumerate(rows):
        if sum(row.leaves) == 1 and row.weight == 0:
            tips[x] = row.leaves.index(1)
    if sorted(tips.values()) != list(range(len(labels))):
        raise ValueError("absent or repeated terminal")
    names = {x: labels[i] for x, i in tips.items()}
    for x in vertices:
        if x not in names:
            names[x] = object()
    children = {t: () for t in tips}
    split = root_bits and len(rows) > 1
    if split:
        children[root] = tuple(x for x in vertices if rows[x].outside)

    def outside(x):
        return int(rows[x].outside if split else x == root)

    # Only unprocessed starting vertices need residual path vectors.
    todo = set(vertices).difference(children)
    ports = {x: {t: rows[x].leaves[i] for t, i in tips.items() if rows[x].leaves[i]}
             for x in todo}
    cost = {x: rows[x].weight for x in todo}
    remaining = {a: 1 - outside(a) for a in tips}
    while todo:
        forks = []
        minima = {}
        for x in todo:
            targets = ports[x]
            if len(targets) == 2 and sum(targets.values()) == 2 and cost[x] == 0:
                forks.append(x)
            elif len(targets) == 1 and sum(targets.values()) == 1 and cost[x] > 0:
                a, = targets
                if a not in minima or cost[x] < cost[minima[a]]:
                    minima[a] = x
        choice = next(((p, a) for p in (*forks, *minima.values())
                       for a in ports[p] if remaining[a] == 1), None)
        if choice is None:
            raise ValueError("no eligible vertex")
        p, anchor = choice
        children[p] = tuple(ports[p])
        for a in children[p]:
            remaining[a] -= 1
        remaining[p] = 1 + cost[p] - outside(p)
        todo.remove(p)
        for x in todo:
            col = ports[x].get(anchor, 0)
            if col == 0:
                continue
            for a in children[p]:
                value = ports[x].get(a, 0) - col
                if value < 0:
                    raise ValueError("inconsistent path column")
                if value:
                    ports[x][a] = value
                else:
                    del ports[x][a]
            ports[x][p] = col
            cost[x] -= col * cost[p]
    if any(remaining.values()):
        raise ValueError("inconsistent incoming degrees")
    return {names[x]: tuple(names[y] for y in ys) for x, ys in children.items()}
