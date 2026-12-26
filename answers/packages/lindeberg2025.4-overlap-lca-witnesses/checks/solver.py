#!/usr/bin/env python3
"""Exact minimum LCA witnesses for arbitrary finite DAGs.

Input JSON: {"vertices": ["r", "a", "b"], "arcs": [["r","a"],["r","b"]]}
Arcs point from ancestors to descendants.  The output treats both LCA membership
and unique-LCA witnesses.  It does not require a unique root or a binary network.

No graph package is required.  Python implementations and bit complexity are
outside the Lean kernel; the accompanying Lean draft proves the recurrence and
its exact witness specification.
"""

from __future__ import annotations
import argparse
import json
from collections import deque
from pathlib import Path


def dag_data(vertices, arcs):
    if len(vertices) != len(set(vertices)):
        raise ValueError("Vertex labels must be distinct.")
    index = {v: i for i, v in enumerate(vertices)}
    out = [set() for _ in vertices]
    indegree = [0] * len(vertices)
    for u, v in arcs:
        if u not in index or v not in index:
            raise ValueError("Every arc endpoint must be in vertices.")
        a, b = index[u], index[v]
        if a == b:
            raise ValueError("Self loops are not allowed.")
        if b not in out[a]:
            out[a].add(b)
            indegree[b] += 1
    queue = deque(i for i, d in enumerate(indegree) if d == 0)
    order = []
    while queue:
        u = queue.popleft()
        order.append(u)
        for v in sorted(out[u]):
            indegree[v] -= 1
            if indegree[v] == 0:
                queue.append(v)
    if len(order) != len(vertices):
        raise ValueError("The input contains a directed cycle.")
    leaves = [i for i, children in enumerate(out) if not children]
    leaf_index = {v: i for i, v in enumerate(leaves)}
    reach = [1 << i for i in range(len(vertices))]
    clusters = [0] * len(vertices)
    for u in reversed(order):
        if u in leaf_index:
            clusters[u] = 1 << leaf_index[u]
        for v in out[u]:
            reach[u] |= reach[v]
            clusters[u] |= clusters[v]
    return {"vertices": vertices, "arcs": arcs, "leaves": leaves,
            "reach": reach, "clusters": clusters}


def obstruction_family(data, vertex, unique):
    universe = data["clusters"][vertex]
    reach = data["reach"]
    if unique:
        blocked = [w for w in range(len(reach)) if not (reach[w] >> vertex) & 1]
    else:
        blocked = [w for w in range(len(reach))
                   if w != vertex and (reach[vertex] >> w) & 1]
    # Intersect with C(v), then retain only maximal distinct forbidden sets.
    candidates = sorted({universe & data["clusters"][w] for w in blocked},
                        key=lambda x: (-x.bit_count(), x))
    maximal = []
    for candidate in candidates:
        if not any(candidate | kept == kept for kept in maximal):
            maximal.append(candidate)
    return maximal


def minimum_cover(masks, q):
    """Memoized suffix recurrence from Dynamic.lean, with iterative scheduling.

    A state (i,S) asks for the fewest remaining leaves whose masks cover S.
    None is infeasible.  There are at most (len(masks)+1)*2**q states.
    """
    full = (1 << q) - 1
    memo = {}
    take = {}
    stack = [(0, full)]
    m = len(masks)
    while stack:
        i, needed = stack[-1]
        state = (i, needed)
        if state in memo:
            stack.pop()
            continue
        if i == m:
            memo[state] = 0 if needed == 0 else None
            stack.pop()
            continue
        skip_state = (i + 1, needed)
        use_state = (i + 1, needed & ~masks[i])
        missing = [dep for dep in (skip_state, use_state) if dep not in memo]
        if missing:
            stack.extend(dict.fromkeys(missing))
            continue
        skip = memo[skip_state]
        use = memo[use_state]
        use = None if use is None else use + 1
        if use is not None and (skip is None or use < skip):
            memo[state], take[state] = use, True
        else:
            memo[state], take[state] = skip, False
        stack.pop()
    optimum = memo[(0, full)]
    if optimum is None:
        return None, [], len(memo)
    selected = []
    needed = full
    for i, mask in enumerate(masks):
        if take[(i, needed)]:
            selected.append(i)
            needed &= ~mask
    assert needed == 0 and len(selected) == optimum
    return optimum, selected, len(memo)


def minimum_witness(data, vertex, unique):
    universe = data["clusters"][vertex]
    leaves = [i for i in range(len(data["leaves"])) if (universe >> i) & 1]
    forbidden = obstruction_family(data, vertex, unique)
    q = len(forbidden)
    if not leaves:
        return {"minimum": None, "witness": [], "spectrum": [], "q": q, "states": 0}
    if not forbidden:
        chosen = [leaves[0]]
        optimum, states = 1, 0
    else:
        masks = [sum((1 << j) for j, C in enumerate(forbidden) if not (C >> x) & 1)
                 for x in leaves]
        optimum, chosen_positions, states = minimum_cover(masks, q)
        chosen = [leaves[i] for i in chosen_positions]
    labels = [data["vertices"][data["leaves"][i]] for i in chosen]
    spectrum = [] if optimum is None else list(range(optimum, len(leaves) + 1))
    return {"minimum": optimum, "witness": labels, "spectrum": spectrum,
            "q": q, "states": states}


def solve(payload):
    data = dag_data(payload["vertices"], payload["arcs"])
    result = {}
    for unique, key in ((False, "LCA"), (True, "unique_LCA")):
        rows = {v: minimum_witness(data, i, unique)
                for i, v in enumerate(data["vertices"])}
        inner = [v for i, v in enumerate(data["vertices"]) if i not in data["leaves"]]
        if not inner:
            common = {"minimum": 1 if data["leaves"] else None,
                      "admissible_positive_sizes": list(range(1, len(data["leaves"]) + 1)),
                      "reason": "There are no inner vertices; all sizes in the source domain are allowed."}
        elif any(rows[v]["minimum"] is None for v in inner):
            common = {"minimum": None, "admissible_positive_sizes": []}
        else:
            low = max(rows[v]["minimum"] for v in inner)
            high = min(len(rows[v]["spectrum"]) + rows[v]["minimum"] - 1 for v in inner)
            common = {"minimum": low if low <= high else None,
                      "admissible_positive_sizes": list(range(low, high + 1))}
        result[key] = {"vertices": rows, "all_inner_vertices": common}
    return {"leaves": [data["vertices"][i] for i in data["leaves"]], "results": result}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    args = parser.parse_args()
    print(json.dumps(solve(json.loads(args.input.read_text())), indent=2))


if __name__ == "__main__":
    main()
