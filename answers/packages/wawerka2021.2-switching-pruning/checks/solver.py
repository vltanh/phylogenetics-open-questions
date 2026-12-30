"""Linear graph traversal for prescribed simultaneous switching pruning.

Input JSON: {"root": "r", "arcs": [["r","a"], ...],
             "leaves": ["x", ...], "forbidden": ["v", ...]}.
All vertices are inferred from arcs and the root. Labelled leaves must be
exactly the graph's sinks. The output distinguishes leaf pruning from the
subsequent suppression of unary vertices.
"""

from __future__ import annotations

import json
import sys
from collections import deque
from pathlib import Path


def prepare(root, arcs, leaves):
    nodes = {root} | {v for e in arcs for v in e}
    out = {v: [] for v in nodes}
    incoming = {v: [] for v in nodes}
    seen = set()
    for u, v in arcs:
        if (u, v) in seen:
            raise ValueError("Duplicate arc")
        seen.add((u, v))
        out[u].append(v)
        incoming[v].append(u)
    if incoming[root] or any(not incoming[v] for v in nodes - {root}):
        raise ValueError("The graph must have exactly the supplied root")
    indegree = {v: len(incoming[v]) for v in nodes}
    queue = deque([root])
    order = []
    while queue:
        u = queue.popleft()
        order.append(u)
        for v in out[u]:
            indegree[v] -= 1
            if not indegree[v]:
                queue.append(v)
    if len(order) != len(nodes):
        raise ValueError("The graph must be acyclic and root-connected")
    if not leaves or set(leaves) != {v for v in nodes if not out[v]}:
        raise ValueError("Labelled leaves must be exactly the nonempty sink set")
    return nodes, out, incoming, order


def reachable(root, out, forbidden):
    if root in forbidden:
        return set(), {}
    reached, predecessor = {root}, {}
    queue = deque([root])
    while queue:
        u = queue.popleft()
        for v in out[u]:
            if v not in forbidden and v not in reached:
                reached.add(v)
                predecessor[v] = u
                queue.append(v)
    return reached, predecessor


def live_vertices(parent, leaves):
    live = set(leaves)
    queue = list(leaves)
    while queue:
        v = queue.pop()
        if v in parent and parent[v] not in live:
            live.add(parent[v])
            queue.append(parent[v])
    return live


def prune_avoiding(root, arcs, leaves, forbidden):
    nodes, out, incoming, order = prepare(root, arcs, leaves)
    forbidden = set(forbidden)
    if not forbidden <= nodes:
        raise ValueError("A forbidden vertex is absent from the graph")
    reached, predecessor = reachable(root, out, forbidden)
    missing = set(leaves) - reached
    if root in forbidden or missing:
        return {
            "feasible": False,
            "unreachable_leaf": next((x for x in leaves if x in missing), None),
            "reachable_after_deletion": [x for x in order if x in reached],
        }
    parent = {
        v: predecessor[v] if v in reached else incoming[v][0]
        for v in order
        if v != root
    }
    live = live_vertices(parent, leaves)
    assert not live & forbidden
    live_children = {u: 0 for u in live}
    for v in live:
        if v in parent:
            live_children[parent[v]] += 1
    return {
        "feasible": True,
        "parent": parent,
        "pruned_vertices": [x for x in order if x not in live],
        "live_before_suppression": [x for x in order if x in live],
        "unary_vertices_for_subsequent_suppression": [
            u for u in order if u in live and live_children[u] == 1
        ],
        "scope": "Witness for the prescribed pruning set.",
    }


def cubic_network(n, edges):
    if n < 2:
        raise ValueError("Need at least two source vertices")
    ports = [[] for _ in range(n)]
    for e, (u, v) in enumerate(edges):
        if u == v or not (0 <= u < n and 0 <= v < n):
            raise ValueError("Source edges must have distinct valid endpoints")
        ports[u].append(e)
        ports[v].append(e)
    if any(len(p) != 3 for p in ports):
        raise ValueError("Every source vertex must have exactly three incident edges")
    arcs = []
    for i in range(n - 1):
        arcs.append((f"s:{i}", f"v:{i}"))
        arcs.append((f"s:{i}", f"s:{i + 1}" if i < n - 2 else f"v:{n - 1}"))
    for v, (a, b, c) in enumerate(ports):
        arcs.extend(
            [
                (f"v:{v}", f"b:{v}"),
                (f"v:{v}", f"r:{a}"),
                (f"b:{v}", f"r:{b}"),
                (f"b:{v}", f"r:{c}"),
            ]
        )
    leaves = [f"l:{e}" for e in range(len(edges))]
    arcs.extend((f"r:{e}", f"l:{e}") for e in range(len(edges)))
    return "s:0", arcs, leaves, ports


def main():
    if len(sys.argv) != 2:
        raise SystemExit("Usage: python checks/solver.py checks/example.json")
    instance = json.loads(Path(sys.argv[1]).read_text())
    print(
        json.dumps(
            prune_avoiding(
                instance["root"],
                instance["arcs"],
                instance["leaves"],
                instance["forbidden"],
            ),
            indent=2,
        )
    )


if __name__ == "__main__":
    main()
