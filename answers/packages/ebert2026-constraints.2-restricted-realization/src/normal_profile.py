"""Normal witnesses retaining the selected hardwired LCA profile of a rooted DAG."""

from graphlib import TopologicalSorter
from networks import hasse, private
from restricted_realization import as_pair


def normalize(graph, pairs):
    """Keep all leaves. A lack of spare labels is a construction limit, not infeasibility."""
    if not graph or any(u not in graph for row in graph.values() for u in row):
        raise ValueError("a nonempty adjacency list with all vertices is required")
    n = sum(not row for row in graph.values())
    if {v for v, row in graph.items() if not row} != set(range(n)):
        raise ValueError("leaf labels must form range(taxa)")
    below = {}
    for v in TopologicalSorter(graph).static_order():
        below[v] = {v}.union(*(below[w] for w in graph[v]))
    if not any(len(desc) == len(graph) for desc in below.values()):
        raise ValueError("a root reaching all vertices is required")
    pairs = sorted({as_pair(n, p) for p in pairs})
    active = {x for p in pairs for x in p}
    chosen = {}
    for x, y in pairs:
        if x == y:
            continue
        common = {u for u, desc in below.items() if x in desc and y in desc}
        # Descendants precede ancestors, so the first common ancestors are minimal.
        found = []
        for v in below:
            if v in common and common.isdisjoint(below[v] - {v}):
                found.append(v)
                chosen[v] = None
                if len(found) == 2:
                    break
    spare = sorted(set(range(n)) - active)
    if len(chosen) > len(spare):
        raise ValueError("not enough spare labels for these representatives")
    tags = {x: x for x in active}
    tags.update(zip(chosen, spare))
    family = {(1 << n) - 1, *(1 << i for i in range(n))}
    if tags:
        family.add(sum(1 << x for x in tags.values()))
    for v in chosen:
        family.add(sum(1 << x for u, x in tags.items() if u in below[v]))
    assert private(family)
    return hasse(family)
