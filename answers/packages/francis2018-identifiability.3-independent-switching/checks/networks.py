"""Pair profiles and landmark inversion on labelled tree-child networks.

Leaves are nonnegative integers and interior vertices are negative integers.
The single-site input is the expected fidelity for each unordered pair.
"""

from collections import defaultdict, deque
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import prod


def pair(a, b):
    return (a, b) if a < b else (b, a)


def unpack(edges):
    parents, children = defaultdict(set), defaultdict(set)
    vertices = set()
    for a, b in edges:
        vertices.update((a, b))
        parents[b].add(a)
        children[a].add(b)
    (root,) = [v for v in vertices if not parents[v]]
    leaves = {v for v in vertices if not children[v]}
    assert len(leaves) >= 2
    assert leaves == {v for v in vertices if v >= 0}
    depth = {}
    while len(depth) < len(vertices):
        ready = {v for v in vertices - depth.keys() if parents[v] <= depth.keys()}
        assert ready
        for v in ready:
            depth[v] = 1 + max((depth[u] for u in parents[v]), default=-1)
    for v in vertices:
        assert (len(parents[v]), len(children[v])) in (
            [(0, 2)] if v == root else [(1, 0)] if v in leaves else [(1, 2), (2, 1)]
        )
        if children[v]:
            assert any(len(parents[c]) == 1 for c in children[v])
    assert all(len(parents[c]) == 1 for c in children[root])
    return parents, children, leaves, root, depth


def tree_path(u, parents, children):
    if not children[u]:
        return u, 0
    leaf, length = min(
        tree_path(v, parents, children) for v in children[u] if len(parents[v]) == 1
    )
    return leaf, length + 1


def canonical(edges):
    """Each vertex has a unique address along a tree path above some leaf."""
    parents, children, _, _, depth = unpack(edges)
    ids = {v: tree_path(v, parents, children) for v in depth}
    assert len(ids) == len(set(ids.values()))
    return frozenset((ids[u], ids[v]) for u, v in edges)


def expand(edges, a, b, hybrid):
    """Invert one directed reduction."""
    if not edges:
        if hybrid or a == b:
            raise ValueError("A root cherry is required.")
        return frozenset(((-1, a), (-1, b)))
    par, _, leaves, _, depth = unpack(edges)
    if a not in leaves or a == b or hybrid != (b in leaves):
        raise ValueError("Incompatible leaf set.")
    u = min(depth) - 1
    (pa,) = par[a]
    out = (edges - {(pa, a)}) | {(pa, u), (u, a)}
    if not hybrid:
        out = out | {(u, b)}
    else:
        (pb,) = par[b]
        v = u - 1
        out = (out - {(pb, b)}) | {(pb, v), (u, v), (v, b)}
    unpack(out)
    return frozenset(out)


def assignment_data(edges):
    """Find witnesses and measure distances directly in every resolved tree."""
    parents, children, leaves, root, depth = unpack(edges)
    order = sorted(
        (v for v in depth if len(parents[v]) == 2), key=lambda v: (depth[v], v)
    )
    landmarks = []
    choices = {}
    for v in order:
        w, u = sorted(parents[v], key=lambda j: (depth[j], j))
        choices[v] = (u, w)
        x, l = tree_path(u, parents, children)
        y, m = tree_path(v, parents, children)
        assert x != y
        landmarks.append((pair(x, y), l + m + 1))
    distances = {}
    for bits in product((0, 1), repeat=len(order)):
        parent = {v: next(iter(parents[v])) for v in depth if v != root}
        parent.update({v: choices[v][b] for v, b in zip(order, bits, strict=True)})
        paths = {}
        for x in leaves:
            p = {x: 0}
            v = x
            while v != root:
                p[parent[v]] = p[v] + 1
                v = parent[v]
            paths[x] = p
        distances[bits] = {
            (x, y): min(
                paths[x][v] + paths[y][v] for v in paths[x].keys() & paths[y].keys()
            )
            for x, y in combinations(sorted(leaves), 2)
        }
    return order, landmarks, distances


def pair_means(distances, z):
    z = Q(z)
    return {
        xy: sum(z ** d[xy] for d in distances.values()) / len(distances)
        for xy in next(iter(distances.values()))
    }


def cross_moment(values, rates):
    return sum(
        values[x]
        * values[y]
        * prod(
            (r if i != j else 1 - r for i, j, r in zip(x, y, rates, strict=True)),
            start=Q(1),
        )
        for x in values
        for y in values
    ) / len(values)


def recover_named(edges, z, means, cross):
    """Recover graph-indexed probabilities from adjacent-site pair moments."""
    z = Q(z)
    order, landmarks, distances = assignment_data(edges)
    if not 0 < z < 1 or pair_means(distances, z) != means:
        raise ValueError("Invalid pair means.")
    fitted = []
    for xy, length in landmarks:
        short = z**length
        residual = {b: short - z ** d[xy] for b, d in distances.items()}
        coefficient = cross_moment(
            residual, fitted + [Q(0)] * (len(order) - len(fitted))
        )
        if coefficient <= 0:
            raise ValueError("Missing landmark contrast.")
        observed = short**2 - 2 * short * means[xy] + cross[xy]
        rate = 1 - observed / coefficient
        if not 0 <= rate <= 1:
            raise ValueError("Inconsistent adjacent-site law.")
        fitted.append(rate)
    for xy, value in cross.items():
        if cross_moment({b: z ** d[xy] for b, d in distances.items()}, fitted) != value:
            raise ValueError("Additional pair contradicts fitted rates.")
    return dict(zip(order, fitted, strict=True))


def networks(n):
    """Enumerate legal cherry expansions with a fixed leaf bound."""
    taxa = set(range(n))
    todo = deque(
        expand(frozenset(), x, y, False) for x, y in combinations(sorted(taxa), 2)
    )
    seen = set()
    while todo:
        g = todo.popleft()
        key = canonical(g)
        if key in seen:
            continue
        seen.add(key)
        parents, children, leaves, root, _ = unpack(g)
        if leaves == taxa:
            yield g
        for x, y in product(leaves, taxa - leaves):
            todo.append(expand(g, x, y, False))
        for x, y in permutations(leaves, 2):
            (parent,) = parents[y]
            if (
                parent != root
                and len(parents[parent]) == 1
                and all(len(parents[u]) == 1 for u in children[parent])
            ):
                todo.append(expand(g, x, y, True))
