"""Deep-coalescence lower bound, optimal trace and exactness certificate."""

from __future__ import annotations

import itertools
import json
import sys
from functools import reduce
from math import inf
from pathlib import Path

from solver import live_vertices, prepare, reachable


def dominated_taxa(order, parents, leaves):
    """Count taxon descendants in the dominator tree of a rooted DAG."""
    width = len(order).bit_length()
    root = order[0]
    height = {root: 0}
    up = {root: [root] * width}

    def meet(a, b):
        if height[a] < height[b]:
            a, b = b, a
        gap = height[a] - height[b]
        for k in range(width):
            if (gap >> k) & 1:
                a = up[a][k]
        if a == b:
            return a
        for k in reversed(range(width)):
            if up[a][k] != up[b][k]:
                a, b = up[a][k], up[b][k]
        return up[a][0]

    for u in order[1:]:
        p = reduce(meet, parents[u])
        height[u] = 1 + height[p]
        up[u] = [p]
        for k in range(1, width):
            half = up[u][-1]
            up[u].append(up[half][k - 1])
    count = {u: 0 for u in order}
    for v in leaves:
        count[v] = 1
    for u in reversed(order[1:]):
        count[up[u][0]] += count[u]
    return count


def removal_flags(order, children, parents, leaves):
    """Use sibling visibility for binary forks and deletion for larger forks."""
    count = dominated_taxa(order, parents, leaves)
    flags = {}
    for u in order:
        out = children[u]
        for v in out:
            if len(out) <= 2:
                flags[u, v] = int(
                    any(w != v and len(parents[w]) == 1 and count[w] > 0 for w in out)
                )
            else:
                restricted = children | {u: [v]}
                seen, _ = reachable(order[0], restricted, set())
                flags[u, v] = int(not set(leaves) <= seen)
    return count, flags


def postorder(gene, leaves):
    """Each occurrence of a taxon receives its own postorder index."""
    cells, stack, ready = [], [(gene, False)], []
    while stack:
        g, combine = stack.pop()
        if combine:
            b, a = ready.pop(), ready.pop()
            cells.append((a, b))
        elif isinstance(g, (list, tuple)) and len(g) == 2:
            stack.extend([(g, True), (g[1], False), (g[0], False)])
            continue
        elif isinstance(g, str) and g in leaves:
            cells.append(g)
        else:
            raise ValueError(
                "Each gene subtree must be a taxon or a pair of gene subtrees"
            )
        ready.append(len(cells) - 1)
    return cells


def dynamic_program(cells, order, children, flags):
    """Minimize the shifted score. Store successors for one minimizing trace."""
    here, down, pairs, step = {}, {}, {}, {}

    def move(g, u, x):
        if x is None:
            return here[g, u]
        return 1 + down[g, x]

    for g, node in enumerate(cells):
        for u in reversed(order):
            if isinstance(node, str):
                here[g, u] = 0 if node == u else inf
            else:
                a, b = node
                moves = [None, *children[u]]
                best = inf
                for x in moves:
                    for y in moves:
                        if x is not None and x == y:
                            continue
                        cost = move(a, u, x) + move(b, u, y)
                        if cost < best:
                            best = cost
                            pairs[g, u] = x, y
                here[g, u] = best
            best = here[g, u]
            step[g, u] = None
            for v in children[u]:
                cost = flags[u, v] + down[g, v]
                if cost < best:
                    best = cost
                    step[g, u] = v
            down[g, u] = best

    top = len(cells) - 1
    image = [None] * len(cells)
    image[top] = min(order, key=lambda u: here[top, u])
    score = here[top, image[top]] - top
    paths = []
    for g in reversed(range(top + 1)):
        if isinstance(cells[g], str):
            continue
        u = image[g]
        for child, first in zip(cells[g], pairs[g, u], strict=True):
            route = [u]
            while first is not None:
                route.append(first)
                first = step[child, first]
            image[child] = route[-1]
            paths.append({"from": g, "to": child, "path": route})
    return score, image, paths


def certify(order, children, parents, leaves, flags, paths):
    """Force each path and prohibit live branches at free intermediate steps."""
    required = {v: set() for v in order}
    skips = {u: set() for u in order}
    for edge in paths:
        route = edge["path"]
        for j, (u, v) in enumerate(itertools.pairwise(route)):
            required[v].add(u)
            if j and flags[u, v] == 0:
                skips[u].add(v)
    allowed = {
        u: [v for v in children[u] if required[v] <= {u} and skips[u] <= {v}]
        for u in order
    }
    seen, pred = reachable(order[0], allowed, set())
    for v in leaves:
        if v not in seen:
            return {"exact": False, "unreachable_taxon": v}
    parent = {v: pred[v] if v in seen else parents[v][0] for v in order[1:]}
    live = live_vertices(parent, leaves)
    deg = {v: 0 for v in order}
    for v in live:
        if v in parent:
            deg[parent[v]] += 1
    return {
        "exact": True,
        "parent": parent,
        "pruned": [u for u in order if u not in live],
        "suppressed": [u for u in order if u in live and deg[u] == 1],
        "retained": [u for u in order if u in live and deg[u] != 1],
    }


def solve(instance):
    root, arcs, leaves = (instance[key] for key in ("root", "arcs", "leaves"))

    def valid(x):
        return isinstance(x, str) and bool(x)

    if not (
        valid(root)
        and isinstance(arcs, list)
        and isinstance(leaves, list)
        and all(
            isinstance(edge, (list, tuple)) and len(edge) == 2 and all(map(valid, edge))
            for edge in arcs
        )
        and all(map(valid, leaves))
        and len(set(leaves)) == len(leaves)
    ):
        raise ValueError(
            "Expected nonempty vertex names, arcs as pairs and distinct taxa"
        )
    _, children, parents, order = prepare(root, arcs, leaves)
    cells = postorder(instance["gene"], set(leaves))
    count, flags = removal_flags(order, children, parents, leaves)
    score, image, paths = dynamic_program(cells, order, children, flags)
    certificate = certify(order, children, parents, leaves, flags, paths)
    return {
        "lower_bound": score,
        "can_prune": [u for u in order if not count[u]],
        "can_suppress": [
            u for u in order if any(flags[u, v] == 0 for v in children[u])
        ],
        "later_charges": [[u, v, flags[u, v]] for u in order for v in children[u]],
        "trace": {"image": image, "edges": paths},
        "trace_certificate": certificate,
    }


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("Usage: python3 checks/bound.py checks/network.json")
    try:
        print(json.dumps(solve(json.loads(Path(sys.argv[1]).read_text())), indent=2))
    except (KeyError, OSError, TypeError, ValueError) as exc:
        raise SystemExit(f"Invalid network or gene tree: {exc}") from exc
