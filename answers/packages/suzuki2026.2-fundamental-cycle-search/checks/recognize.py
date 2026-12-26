"""Exact level-one support network search for rooted almost-binary DAGs."""

from argparse import ArgumentParser
from collections import defaultdict
from itertools import product
import json


def adjacency(arcs):
    incoming, outgoing = defaultdict(list), defaultdict(list)
    for u, v in arcs:
        outgoing[u].append((u, v))
        incoming[v].append((u, v))
    return incoming, outgoing


def validate(root, arcs):
    if not arcs or len(arcs) != len(set(arcs)):
        raise ValueError("Expected nonempty, distinct arcs")
    incoming, outgoing = adjacency(arcs)
    vertices = set(incoming) | set(outgoing)
    if set(vertices) - set(incoming) != {root}:
        raise ValueError("The specified root must be the only source")
    if any(len(incoming[v]) > 2 or len(outgoing[v]) > 2 for v in vertices):
        raise ValueError("The in- and outdegree bounds are two")
    if any(len(incoming[v]) != 1 for v in vertices if not outgoing[v]):
        raise ValueError("Every leaf must have indegree one")
    pending = {v: len(incoming[v]) for v in vertices}
    order = [root]
    for u in order:
        for _, v in outgoing[u]:
            pending[v] -= 1
            if not pending[v]:
                order.append(v)
    if len(order) != len(vertices):
        raise ValueError("Expected an acyclic network")
    return incoming, outgoing


def blocks(root, arcs):
    """Yield the arc sets of undirected blocks using an explicit DFS stack."""
    neighbors = defaultdict(list)
    for arc in arcs:
        u, v = arc
        neighbors[u].append((v, arc))
        neighbors[v].append((u, arc))
    index = {root: 0}
    low = {root: 0}
    parent = {}
    pending = []
    frames = [(root, iter(neighbors[root]))]
    while frames:
        u, adjacent = frames[-1]
        item = next(adjacent, None)
        if item is not None:
            v, arc = item
            if v not in index:
                parent[v] = (u, arc)
                low[v] = index[v] = len(index)
                pending.append(arc)
                frames.append((v, iter(neighbors[v])))
            elif v != parent.get(u, (None, None))[0] and index[v] < index[u]:
                low[u] = min(low[u], index[v])
                pending.append(arc)
            continue
        frames.pop()
        if u not in parent:
            continue
        v, edge = parent[u]
        low[v] = min(low[v], low[u])
        if low[u] >= index[v]:
            block = [pending.pop()]
            while block[-1] != edge:
                block.append(pending.pop())
            yield sorted(block)


def arborescences(incoming, forced):
    choices = []
    for arcs in incoming.values():
        preferred = [arc for arc in arcs if arc in forced]
        if arcs:
            choices.append(preferred[:1] if preferred else arcs)
    return product(*choices)


def path_masks(root, tree):
    """The XOR of two root masks encodes their unique undirected tree path."""
    outgoing = defaultdict(list)
    for i, (u, v) in enumerate(tree):
        outgoing[u].append((v, 1 << i))
    masks = {root: 0}
    queue = [root]
    for u in queue:
        for v, bit in outgoing[u]:
            masks[v] = masks[u] | bit
            queue.append(v)
    return masks


def choice_groups(root, tree, outgoing, must_preserve):
    masks = path_masks(root, tree)
    occupied = {u for u, _ in tree}
    return [
        [(arc, masks[arc[0]] ^ masks[arc[1]]) for arc in outgoing[u]]
        for u in sorted(must_preserve - occupied)
    ]


def implication_components(graph, reverse):
    order, seen = [], set()
    for start in range(len(graph)):
        if start in seen:
            continue
        seen.add(start)
        frames = [(start, iter(graph[start]))]
        while frames:
            u, outgoing = frames[-1]
            v = next(outgoing, None)
            if v is None:
                order.append(u)
                frames.pop()
            elif v not in seen:
                seen.add(v)
                frames.append((v, iter(graph[v])))
    component = [-1] * len(graph)
    next_component = 0
    for start in reversed(order):
        if component[start] >= 0:
            continue
        start_id = next_component
        next_component += 1
        component[start] = start_id
        stack = [start]
        while stack:
            u = stack.pop()
            for v in reverse[u]:
                if component[v] < 0:
                    component[v] = start_id
                    stack.append(v)
    return component


def disjoint_choices(groups):
    """Return one arc per group whose tree paths are pairwise edge-disjoint."""
    graph = [[] for _ in range(2 * len(groups))]
    reverse = [[] for _ in graph]

    def implies(u, v):
        graph[u].append(v)
        reverse[v].append(u)

    for i, group in enumerate(groups):
        if len(group) == 1:
            implies(2 * i + 1, 2 * i)
        for j in range(i):
            for a, (_, left) in enumerate(group):
                for b, (_, right) in enumerate(groups[j]):
                    if left & right:
                        u, v = 2 * i + a, 2 * j + b
                        implies(u, v ^ 1)
                        implies(v, u ^ 1)
    component = implication_components(graph, reverse)
    choices = []
    for i, group in enumerate(groups):
        left, right = component[2 * i:2 * i + 2]
        if left == right:
            return None
        choices.append(group[int(right > left)][0])
    return choices


def solve(root, arcs):
    """Return a level-at-most-one support, or None if there is no such support."""
    _, original_out = validate(root, arcs)
    support = []
    for block in blocks(root, arcs):
        if len(block) == 1:
            support.extend(block)
            continue
        incoming, outgoing = adjacency(block)
        entries = set(outgoing) - set(incoming)
        entry, = entries
        must_preserve = {u for u in outgoing if len(outgoing[u]) == len(original_out[u])}
        forced = {arc for arc in block if len(original_out[arc[0]]) == 1}
        for tree in arborescences(incoming, forced):
            groups = choice_groups(entry, tree, outgoing, must_preserve)
            extra = disjoint_choices(groups)
            if extra is not None:
                support.extend(tree)
                support.extend(extra)
                break
        else:
            return None
    return sorted(support)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("input", help="JSON file with integer root and directed arcs")
    args = parser.parse_args()
    with open(args.input, encoding="utf-8") as stream:
        data = json.load(stream)
    support = solve(data["root"], [tuple(arc) for arc in data["arcs"]])
    print(json.dumps({"feasible": support is not None, "arcs": support}))


if __name__ == "__main__":
    main()
