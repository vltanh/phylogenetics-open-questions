"""Enumerate capacitated cycle representatives by distinct indegree profile."""

from argparse import ArgumentParser
from collections import deque
from pathlib import Path
import json


def edge(u, v):
    return min(u, v), max(u, v)


def adjacency(edges):
    neighbors = {}
    for u, v in edges:
        neighbors.setdefault(u, set()).add(v)
        neighbors.setdefault(v, set()).add(u)
    return neighbors


def spanning_tree(graph):
    first = min(graph)
    order = [first]
    parent = {first: None}
    depth = {first: 0}
    for u in order:
        for v in sorted(graph[u]):
            if v not in parent:
                parent[v] = u
                depth[v] = depth[u] + 1
                order.append(v)
    if len(parent) != len(graph):
        raise ValueError("The input graph must be connected")
    return parent, depth


def fundamental_basis(edges):
    parent, depth = spanning_tree(adjacency(edges))
    for u, v in sorted(edges):
        if parent[u] == v or parent[v] == u:
            continue
        left, right = [u], [v]
        while left[-1] != right[-1]:
            if depth[left[-1]] >= depth[right[-1]]:
                left.append(parent[left[-1]])
            else:
                right.append(parent[right[-1]])
        yield left + right[-2::-1] if len(right) > 1 else left


def checked_cycles(edges, basis):
    indices = {e: i for i, e in enumerate(sorted(edges))}
    echelon = {}
    for row in basis:
        if len(row) < 3 or len(set(row)) != len(row):
            raise ValueError("Each basis row must list the vertices of a simple cycle in order")
        mask = 0
        for u, v in zip(row, row[1:] + row[:1], strict=True):
            if edge(u, v) not in indices:
                raise ValueError("A basis cycle uses an edge outside the input")
            mask |= 1 << indices[edge(u, v)]
        while mask and mask.bit_length() in echelon:
            mask ^= echelon[mask.bit_length()]
        if not mask:
            raise ValueError("The supplied cycles are dependent")
        echelon[mask.bit_length()] = mask
        yield frozenset(row)
    if len(echelon) != len(edges) - len(adjacency(edges)) + 1:
        raise ValueError("The basis size must equal the cycle rank")


def complete_profile_exists(incident, bounds, prefix, remaining):
    """Test a fixed prefix by saturating one unit of flow from each cycle."""
    cycle_count = len(incident)
    if (remaining < 0 or sum(prefix) + remaining != cycle_count or len(prefix) > len(bounds)
            or any(not 0 <= count <= bounds[i] for i, count in enumerate(prefix))):
        return False
    offset = 1 + cycle_count
    aggregate = offset + len(bounds)
    sink = aggregate + 1
    residual = [{} for _ in range(sink + 1)]

    def arc(u, v, cap):
        if cap:
            residual[u][v] = cap
            residual[v][u] = 0

    for cycle, row in enumerate(incident, start=1):
        arc(0, cycle, 1)
        for vertex in row:
            arc(cycle, offset + vertex, 1)
    for i, cap in enumerate(bounds):
        if i < len(prefix):
            arc(offset + i, sink, prefix[i])
        else:
            arc(offset + i, aggregate, cap)
    arc(aggregate, sink, remaining)
    for _ in incident:
        queue = [0]
        parent = {0: None}
        for u in queue:
            for v, cap in residual[u].items():
                if cap and v not in parent:
                    parent[v] = u
                    queue.append(v)
            if sink in parent:
                break
        if sink not in parent:
            return False
        v = sink
        while v:
            u = parent[v]
            residual[u][v] -= 1
            residual[v][u] += 1
            v = u
    return True


def profiles(cycles, capacities):
    """Yield each capacity-bounded histogram of cycle choices exactly once."""
    if not cycles:
        yield {}
        return
    if any(not cycle for cycle in cycles):
        return
    vertices = sorted(set().union(*cycles))
    rank = len(cycles)
    index = {v: i for i, v in enumerate(vertices)}
    incident = [tuple(index[v] for v in row) for row in cycles]
    bounds = [min(capacities[v], rank) for v in vertices]
    prefix = []
    remaining = rank
    stack = [iter(range(bounds[0] + 1))]
    while stack:
        if len(prefix) == len(stack):
            remaining += prefix.pop()
        count = next(stack[-1], None)
        if count is None:
            stack.pop()
            continue
        prefix.append(count)
        remaining -= count
        if not complete_profile_exists(incident, bounds, prefix, remaining):
            continue
        if remaining == 0:
            yield {v: prefix[i] for i, v in enumerate(vertices[:len(prefix)]) if prefix[i]}
        elif len(prefix) < len(bounds):
            stack.append(iter(range(min(bounds[len(prefix)], remaining) + 1)))


def force_orientation(edges, root_edge, excess):
    root = max(v for e in edges for v in e) + 1
    u, v = root_edge
    subdivided = edges - {root_edge} | {edge(root, u), edge(root, v)}
    residual = adjacency(subdivided)
    need = {v: (0 if v == root else 1 + excess.get(v, 0)) for v in residual}
    queue = deque([root])
    arcs = set()
    while queue:
        v = queue.popleft()
        for w in residual[v]:
            arcs.add((v, w))
            residual[w].remove(v)
            need[w] -= 1
            if need[w] < 0:
                return None
            if need[w] == 0:
                queue.append(w)
        residual[v].clear()
    return (root, arcs) if not any(need.values()) else None


def orientations(edges, basis=None):
    """Yield each rooted phylogenetic orientation of a simple connected input once."""
    raw_edges = tuple(edges)
    edges = {edge(u, v) for u, v in raw_edges}
    graph = adjacency(edges)
    if (not graph or len(edges) != len(raw_edges) or any(u == v for u, v in edges)
            or any(len(row) == 2 for row in graph.values())):
        raise ValueError("Expected nonempty simple edges and no vertex of degree two")
    if basis is None:
        cycles = tuple(map(frozenset, fundamental_basis(edges)))
    else:
        spanning_tree(graph)
        cycles = tuple(checked_cycles(edges, map(list, basis)))
    capacities = {v: max(0, len(neighbors) - 2) for v, neighbors in graph.items()}
    roots = sorted(edges)
    for excess in profiles(cycles, capacities):
        for root_edge in roots:
            found = force_orientation(edges, root_edge, excess)
            if found is not None:
                yield root_edge, excess, found


def class_orientation(edges, accepts, basis=None):
    return next((record for record in orientations(edges, basis) if accepts(*record[2])), None)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    args = parser.parse_args()
    data = json.loads(args.input.read_text())
    result = class_orientation(data["edges"], lambda root, arcs: True, data.get("basis"))
    if result is None:
        print("null")
    else:
        root_edge, excess, (root, arcs) = result
        print(json.dumps({"root_edge": root_edge, "excess": excess, "root": root, "arcs": sorted(arcs)}))


if __name__ == "__main__":
    main()
