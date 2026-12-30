"""Enumerate plane cores and the dual graphs on their bounded and exceptional faces."""

from bisect import bisect_left
from collections import deque
from functools import cache
from itertools import product


def edges_to_darts(edges):
    return tuple(v for a, b in edges for v in (a, b))


def rotations(flat, rotation):
    """Dart 2i starts at the first endpoint. Its reverse has number 2i+1."""
    if not rotation or not all(rotation):
        raise ValueError("A rotation must give a nonempty row at every vertex")
    if sorted(d for row in rotation for d in row) != list(range(len(flat))):
        raise ValueError("Each dart must occur exactly once")
    sigma = [None] * len(flat)
    for v, row in enumerate(rotation):
        for i, d in enumerate(row):
            if flat[d] != v:
                raise ValueError("Dart is in the wrong vertex row")
            sigma[d] = row[(i + 1) % len(row)]
    return tuple(sigma)


def connected(sigma, rev):
    reached = {0}
    queue = [0]
    while queue:
        d = queue.pop()
        for e in (sigma[d], rev[d]):
            if e not in reached:
                reached.add(e)
                queue.append(e)
    return len(reached) == len(sigma)


def faces(sigma, rev):
    used = set()
    for start in range(len(sigma)):
        if start in used:
            continue
        row = []
        d = start
        while d not in used:
            row.append(d)
            used.add(d)
            d = sigma[rev[d]]
        yield tuple(row)


def degree_sequences(n, total, lower=3):
    if n == 1:
        if total >= lower:
            yield (total,)
        return
    for d in range(lower, total // n + 1):
        for tail in degree_sequences(n - 1, total - d, d):
            yield (d,) + tail


def pairings(remaining, rev):
    if not remaining:
        yield tuple(rev)
        return
    u = remaining[0]
    for i, v in enumerate(remaining[1:], 1):
        rev[u], rev[v] = v, u
        yield from pairings(remaining[1:i] + remaining[i + 1:], rev)


def rooted(sigma, rev, start):
    """Canonical code for a connected map with a designated first dart."""
    seen, order = {start: 0}, deque([start])
    code = []
    while order:
        d = order.popleft()
        for e in (sigma[d], rev[d]):
            if e not in seen:
                seen[e] = len(seen)
                order.append(e)
            code.append(seen[e])
    return tuple(code)


def plane_cores(f):
    """Each answer lists the face darts with the exterior walk first."""
    if f == 1:
        yield (1, 0), ((0,), (1,))
        return
    seen = set()
    for size in range(1, 2 * f - 1):
        darts = 2 * (size + f - 1)
        for degrees in degree_sequences(size, darts):
            sigma = []
            for d in degrees:
                i = len(sigma)
                sigma.extend((*range(i + 1, i + d), i))
            for rev in pairings(tuple(range(darts)), [None] * darts):
                if not connected(sigma, rev):
                    continue
                fs = tuple(faces(sigma, rev))
                if len(fs) != f + 1:
                    continue
                for i, outside in enumerate(fs):
                    key = min(rooted(sigma, rev, d) for d in outside)
                    if key in seen:
                        continue
                    seen.add(key)
                    yield rev, (outside,) + fs[:i] + fs[i + 1:]


def make_dual(rev, fs, used):
    """A selected exterior nonbridge has one anchor or a run of anchors.

    Each pair in roles is a base in the small dual and a singleton flag.
    Only the exceptional gap after each occupied edge is a singleton role.
    """
    outside, inner = fs[0], fs[1:]
    f = len(inner)
    internal = {d: i for i, row in enumerate(inner) for d in row}
    occupied = tuple(sorted(used))
    by_dart = {d: f + (bisect_left(occupied, i) - 1) % len(occupied)
               for i, d in enumerate(outside)}
    graph, roles = set(), []

    def add(u, v):
        if u != v:
            graph.add((min(u, v), max(u, v)))

    for d, e in enumerate(rev):
        if d < e:
            add(internal.get(d, by_dart.get(d)), internal.get(e, by_dart.get(e)))
    for j, i in enumerate(occupied):
        base = internal[rev[outside[i]]]
        add(f + j, base)
        if used[i] == 2:
            roles.append((base, False))
        roles.append((f + j, True))
    return tuple(sorted(graph)), tuple(roles)


@cache
def templates(f):
    if f < 1:
        return ()
    result = set()
    for rev, fs in plane_cores(f):
        slots = [i for i, d in enumerate(fs[0]) if rev[d] not in fs[0]]
        for state in product(range(3), repeat=len(slots)):
            used = {i: k for i, k in zip(slots, state) if k}
            if used:
                result.add(make_dual(rev, fs, used))
    return tuple(sorted(result, key=lambda item: (len(item[1]), item)))


def adjacency(edges, vertices):
    rows = [[] for _ in range(vertices)]
    for i, (a, b) in enumerate(edges):
        rows[a].append((b, i))
        rows[b].append((a, i))
    return rows
