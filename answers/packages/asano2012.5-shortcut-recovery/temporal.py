"""Recognize and count reduced time-consistent tree-child realizations."""
from collections import Counter
from itertools import combinations
import json
import sys

from solve import recover


def order(rows):
    rows = [frozenset(r) for r in rows]
    vertices = {(c, i) for c, n in Counter(rows).items() for i in range(n)}
    if not rows or frozenset() in rows:
        return None
    labels = frozenset().union(*rows)
    if labels not in rows or any(frozenset({j}) not in rows for j in labels):
        return None
    arcs = recover(rows, shortcuts=False)
    parents = {v: set() for v in vertices}
    children = {v: set() for v in vertices}
    for a, b in arcs:
        parents[b].add(a)
        children[a].add(b)
    return vertices, arcs, parents, children


def paths(vertices, arcs):
    down = {v: {v} for v in vertices}
    for u, v in arcs:
        down[u].add(v)
    for z in vertices:
        for v in vertices:
            if z in down[v]:
                down[v].update(down[z])
    return down


def close(data, seed):
    """Return the least feasible hybrid set above seed and all available shortcuts."""
    v, arcs, parents, children = data
    h = set(seed) | {z for z in v if len(parents[z]) > 1 or len(children[z]) == 1}
    while True:
        if any(not parents[y] for y in h):
            return None
        if any(c and c <= h for c in children.values()):
            return None
        weak = paths(v, arcs | {(y, x) for x, y in arcs if y in h})
        force = {x for x, y in arcs if y in h and len(parents[y]) == 1}
        force.update(y for x, y in arcs if x in weak[y])
        if force <= h:
            break
        h.update(force)
    down = paths(v, arcs)
    free = {y: {x for x in weak[y] if x != y and y in down[x] and x not in parents[y]}
            for y in h}
    return h, free


def recognize(rows):
    """Return no graph, a unique graph, or distinct canonical witnesses."""
    data = order(rows)
    if data is None:
        return []
    base = close(data, ())
    if base is None:
        return []
    v, arcs, parents, _ = data

    def maximum(free):
        return arcs | {(x, y) for y, opts in free.items() for x in opts}

    h, opts = base
    first = maximum(opts)
    for p, y in arcs:
        if p in h and y in h:
            a = next(iter(parents[p]))
            return [first, first - {(a, y)}]
    for z in v - h:
        alt = close(data, {z})
        if alt is not None:
            return [first, maximum(alt[1])]
    return [first]


def count(rows):
    """Enumerate hybrid sets and multiply independent incoming choices."""
    data = order(rows)
    if data is None:
        return 0
    base = close(data, ())
    if base is None:
        return 0
    v, arcs, parents, _ = data
    unforced = v - base[0]
    total = 0
    for k in range(len(unforced) + 1):
        for chosen in combinations(unforced, k):
            h = base[0].union(chosen)
            ans = close(data, h)
            if ans is None or ans[0] != h:
                continue
            ways = 1
            for y, eligible in ans[1].items():
                ways *= (1 << len(eligible)) - (len(parents[y]) == 1)
            total += ways
    return total


if __name__ == "__main__":
    profile = json.load(sys.stdin)
    witnesses = recognize(profile)
    print(["infeasible", "unique", "ambiguous"][len(witnesses)])
    if "--count" in sys.argv:
        print(count(profile))
