#!/usr/bin/env python3
"""Independent finite audit: literal rooted trees versus clique-minor branch sets.

No external packages. This is a bounded regression check, not the general proof.
"""
from functools import lru_cache
from itertools import combinations, product
import json


@lru_cache(None)
def partitions(s):
    s = tuple(sorted(s))
    if not s:
        return ((),)
    x, rest = s[0], s[1:]
    result = []
    for p in partitions(rest):
        result.append(((x,),) + p)
        for i in range(len(p)):
            q = list(p)
            q[i] = tuple(sorted((x,) + p[i]))
            result.append(tuple(sorted(q)))
    return tuple(result)


@lru_cache(None)
def trees(s):
    if len(s) == 1:
        return (s[0],)
    out = []
    for p in partitions(s):
        if len(p) < 2:
            continue
        for child in product(*(trees(b) for b in p)):
            out.append(child)
    return tuple(out)


@lru_cache(None)
def leaves(t):
    if isinstance(t, int):
        return frozenset((t,))
    return frozenset().union(*(leaves(c) for c in t))


def connected(s, adj):
    if not s:
        return False
    todo = [next(iter(s))]
    seen = set(todo)
    while todo:
        x = todo.pop()
        for y in adj[x] & set(s) - seen:
            seen.add(y)
            todo.append(y)
    return seen == set(s)


def cross(a, b, adj):
    return any(adj[x] & set(b) for x in a)


def lasso(t, adj):
    if isinstance(t, int):
        return True
    return all(lasso(c, adj) for c in t) and all(
        cross(leaves(a), leaves(b), adj) for a, b in combinations(t, 2)
    )


def binary_tree(s, adj):
    """Grow connected prefixes; return a concrete rooted binary tree."""
    remaining = set(s)
    x = min(remaining)
    remaining.remove(x)
    chosen = {x}
    t = x
    while remaining:
        y = next(y for y in sorted(remaining) if adj[y] & chosen)
        remaining.remove(y)
        chosen.add(y)
        t = (t, y)
    return t


def complete(branches, vertices, adj):
    """Absorb unused vertices into adjacent branch sets, then attach binary trees."""
    b = [set(x) for x in branches]
    remaining = set(vertices) - set().union(*b)
    while remaining:
        found = False
        for y in sorted(remaining):
            for part in b:
                if adj[y] & part:
                    part.add(y)
                    remaining.remove(y)
                    found = True
                    break
            if found:
                break
        assert found
    t = tuple(binary_tree(part, adj) for part in b)
    assert leaves(t) == frozenset(vertices)
    assert lasso(t, adj)
    return t


def main():
    summary = []
    model_certificates = 0
    for n in range(1, 6):
        vertices = tuple(range(n))
        pairs = tuple(combinations(vertices, 2))
        ts = trees(vertices)
        partial_partitions = []
        for mask in range(1, 1 << n):
            subset = tuple(x for x in vertices if mask >> x & 1)
            partial_partitions.extend(p for p in partitions(subset) if len(p) >= 2)
        connected_graphs = 0
        for edges in range(1 << len(pairs)):
            adj = [set() for _ in vertices]
            for i, (a, b) in enumerate(pairs):
                if edges >> i & 1:
                    adj[a].add(b)
                    adj[b].add(a)
            conn = connected(vertices, adj)
            valid = tuple(t for t in ts if lasso(t, adj))
            assert bool(valid) == conn, (n, edges, "existence")
            if not conn:
                continue
            connected_graphs += 1
            degrees = {len(t) for t in valid if not isinstance(t, int)}
            minor_degrees = set()
            for p in partial_partitions:
                if all(connected(b, adj) for b in p) and all(
                    cross(a, b, adj) for a, b in combinations(p, 2)
                ):
                    minor_degrees.add(len(p))
                    t = complete(p, vertices, adj)
                    assert len(t) == len(p)
                    model_certificates += 1
            assert degrees == minor_degrees, (n, edges, degrees, minor_degrees)
            if degrees:
                assert degrees == set(range(2, max(degrees) + 1))
            for t in valid:
                def all_degrees(t):
                    if isinstance(t, int):
                        return set()
                    return {len(t)}.union(*(all_degrees(c) for c in t))
                assert all_degrees(t) <= degrees
        summary.append({"n": n, "graphs": 1 << len(pairs),
                        "connected_graphs": connected_graphs,
                        "rooted_tree_shapes_with_labels": len(ts)})
    print(json.dumps({"status": "passed", "exhaustive": summary,
                      "completed_minor_certificates": model_certificates}, indent=2))


if __name__ == "__main__":
    main()
