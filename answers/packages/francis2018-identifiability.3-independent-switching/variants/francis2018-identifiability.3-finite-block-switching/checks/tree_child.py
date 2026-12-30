"""Exact reconstruction from pair observations in a tree-child network.

Leaves are nonnegative integers and interior vertices are negative integers.
The single-site input is the expected fidelity for each unordered pair.
"""

from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations, product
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


def decode_lengths(value, N, degree, fidelity):
    """Invert a bounded rational moment on the probability grid with step 1/N."""
    z = Q(fidelity)
    a, b = z.numerator, z.denominator
    if not 0 < a < b or not 0 < N < a + b or degree < 2:
        raise ValueError("Require 0 < a/b < 1, 0 < N < a+b and a length bound of at least two.")
    encoded = Q(value) * N * b**degree
    if encoded.denominator != 1:
        raise ValueError("Nonintegral length code.")
    stack = [(degree, encoded.numerator, N, {})]
    while stack:
        k, code, left, counts = stack.pop()
        if k == 1:
            if code == 0 and left == 0:
                return counts
            continue
        residue = (code * pow(a, -k, b)) % b
        for digit in range(residue, left + 1, b):
            remaining = code - digit * a**k
            if remaining >= 0:
                stack.append((k - 1, remaining // b, left - digit, counts | {k: digit}))
    raise ValueError("Inconsistent length counts.")


def decode_means(means, R, degree, fidelity):
    """Evaluate the pair polynomials at one half and two."""
    N = 2**R
    low, high = {}, {}
    for xy, value in means.items():
        counts = decode_lengths(value, N, degree, fidelity)
        low[xy] = sum(Q(c, N * 2**k) for k, c in counts.items())
        high[xy] = sum(Q(c * 2**k, N) for k, c in counts.items())
    return low, high


def reduce_profile(F, z, x, y, hybrid):
    """Invert one cherry insertion in the pair generating functions."""
    out = {}
    for (a, b), v in F.items():
        if not hybrid and y in (a, b):
            continue
        if pair(x, y) == (a, b):
            out[a, b] = (2 * v - z**3) / z**2
        elif x in (a, b):
            out[a, b] = v / z
        elif y in (a, b):
            c = b if y == a else a
            out[a, b] = 2 * v / z - F[pair(x, c)]
        else:
            out[a, b] = v
    return out


def recover_graph(means, R, fidelity=None):
    """Reconstruct from exact pair means at a known rational fidelity."""
    n = len({x for key in means for x in key})
    if n < 2 or len(means) != n * (n - 1) // 2 or R < 0:
        raise ValueError("Invalid bounds or pair table.")
    fidelity = Q(1, 2**R + 1) if fidelity is None else Q(fidelity)
    low, high = decode_means(means, R, 2 * n + 2 * R - 2, fidelity)
    history = []
    while low:
        if len(history) >= n + R - 1:
            raise ValueError("Too many reductions.")
        eligible = [
            xy
            for xy, value in low.items()
            if value == Q(1, 4) or Q(1, 16) < value < Q(1, 8)
        ]
        if not eligible:
            raise ValueError("Missing reducible pair.")
        x, y = min(eligible)
        hybrid = low[x, y] != Q(1, 4)
        if hybrid:
            z = next(c for key in low for c in key if c not in (x, y))
            if high[pair(x, z)] > high[pair(y, z)]:
                x, y = y, x
        history.append((x, y, hybrid))
        low = reduce_profile(low, Q(1, 2), x, y, hybrid)
        high = reduce_profile(high, Q(2), x, y, hybrid)
    graph = frozenset()
    for step in reversed(history):
        graph = expand(graph, *step)
    order, _, distances = assignment_data(graph)
    if len(order) > R or pair_means(distances, fidelity) != means:
        raise ValueError("Reconstructed network does not fit the observations.")
    return graph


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
