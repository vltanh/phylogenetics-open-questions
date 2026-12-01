#!/usr/bin/env python3
"""Exact RF sphere counts for the original Robinson--Foulds (1981) tree class.

Only integer arithmetic and Python's standard library are used. Polynomials
are lists of coefficients in increasing order. The public input accepts taxa
at arbitrary vertices, including several taxa at the same vertex. A tree is
counted once up to its label-preserving graph isomorphism, never by its number
of binary resolutions or contraction histories.
"""

from __future__ import annotations

import argparse
import json
from math import comb
from pathlib import Path

Poly = list[int]


def trim(p: Poly) -> Poly:
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return p


def add(p: Poly, q: Poly) -> Poly:
    r = [0] * max(len(p), len(q))
    for i, x in enumerate(p):
        r[i] += x
    for i, x in enumerate(q):
        r[i] += x
    return trim(r)


def mul(p: Poly, q: Poly) -> Poly:
    r = [0] * (len(p) + len(q) - 1)
    for i, x in enumerate(p):
        if x:
            for j, y in enumerate(q):
                if y:
                    r[i + j] += x * y
    return trim(r)


def shift(p: Poly, k: int = 1) -> Poly:
    return trim([0] * k + p)


def star_polynomials(n: int) -> dict[int, Poly]:
    """q[d][j] counts ordinary unrooted d-leaf trees with j internal edges.

    The leaf-insertion recurrence is classical (Felsenstein 1978; Steel 1989,
    Lemma 1.3). Retaining this recurrence in integer coefficient form avoids
    rational generating functions and any interpolation.
    """
    q = {3: [1]}
    for d in range(4, n + 1):
        prev = q[d - 1]
        cur = [0] * (d - 2)
        for j in range(d - 2):
            if j < len(prev):
                cur[j] += (j + 1) * prev[j]
            if j:
                cur[j] += (d + j - 2) * prev[j - 1]
        q[d] = cur
    return q


def compatible(a: int, b: int) -> bool:
    """Laminarity of split sides oriented away from taxon zero."""
    return not a & b or a & b == a or a & b == b


def core(n: int, splits: set[int]) -> tuple[list[int], list[tuple[int, int]]]:
    """The weighted internal-vertex tree of the all-trivial-split completion.

    Its vertex weights are degree minus two. All are positive and their sum
    is n-2. 'splits' contains only nontrivial sides not containing taxon zero.
    """
    if n < 3:
        raise ValueError("the weighted core is used only for n >= 3")
    ground = (1 << n) - 2
    ss = sorted(splits, key=lambda s: (s.bit_count(), s))
    for s in ss:
        if s <= 0 or s & ~ground or not 2 <= s.bit_count() <= n - 2:
            raise ValueError("invalid oriented nontrivial split")
    if any(not compatible(s, t) for i, s in enumerate(ss) for t in ss[i + 1 :]):
        raise ValueError("the splits are incompatible")
    clusters = ss + [ground]
    index = {s: i for i, s in enumerate(clusters)}
    degree = [0] * len(clusters)
    edges: list[tuple[int, int]] = []
    for s in ss:
        parent = min((t for t in clusters if s != t and s & t == s), key=int.bit_count)
        u, v = index[s], index[parent]
        edges.append((u, v))
        degree[u] += 1
        degree[v] += 1
    for i in range(1, n):
        parent = min((s for s in clusters if s >> i & 1), key=int.bit_count)
        degree[index[parent]] += 1
    degree[index[ground]] += 1  # the anchor taxon
    weights = [d - 2 for d in degree]
    assert min(weights) >= 1 and sum(weights) == n - 2
    return weights, edges


def core_polynomial(weights: list[int], edges: list[tuple[int, int]], q: dict[int, Poly]) -> Poly:
    """Evaluate the contraction/cut sum without enumerating its 2^m terms.

    A state gives the total weight of the component containing the subtree
    root. Closed components have already contributed their q-polynomial.
    The two edge choices have factors z and 1-z^2, respectively.
    """
    neighbours: list[list[int]] = [[] for _ in weights]
    for u, v in edges:
        neighbours[u].append(v)
        neighbours[v].append(u)

    def close(states: dict[int, Poly]) -> Poly:
        result = [0]
        for b, p in states.items():
            result = add(result, mul(p, q[b + 2]))
        return result

    parents = {0: -1}
    order = [0]
    for v in order:
        for u in neighbours[v]:
            if u == parents[v]:
                continue
            if u in parents:
                raise ValueError("the weighted core must be a tree")
            parents[u] = v
            order.append(u)
    if len(order) != len(weights):
        raise ValueError("the weighted core must be connected")

    tables: dict[int, dict[int, Poly]] = {}
    for v in reversed(order):
        states = {weights[v]: [1]}
        for u in neighbours[v]:
            if u == parents[v]:
                continue
            child = tables.pop(u)
            closed_child = close(child)
            nxt: dict[int, Poly] = {}
            for a, p in states.items():
                # Retain the common split: close the child's component.
                term = mul(mul(p, closed_child), [1, 0, -1])
                nxt[a] = add(nxt.get(a, [0]), term)
                # Contract this reference edge: merge open components.
                for b, r in child.items():
                    term = shift(mul(p, r))
                    nxt[a + b] = add(nxt.get(a + b, [0]), term)
            states = nxt
        tables[v] = states

    return close(tables[0])


def distribution_from_splits(n: int, splits: set[int], *, general: bool = True) -> Poly:
    """Count trees at each RF distance from a reference nontrivial split set.

    With general=True the null universe is every general 1981 tree, uniform
    by isomorphism class. With general=False it is every ordinary leaf-only
    tree, at arbitrary resolution. In the latter case the reference is the
    all-trivial-split completion. Neither option is the binary-only null.
    The reference's trivial splits are immaterial to the general counts.
    """
    if n < 2:
        raise ValueError("the source model assumes at least two taxa")
    if n == 2:
        if splits:
            raise ValueError("two taxa have no nontrivial split")
        return [1, 1] if general else [1]
    weights, edges = core(n, splits)
    ordinary = core_polynomial(weights, edges, star_polynomials(n))
    assert ordinary[0] == 1 and all(c >= 0 for c in ordinary)
    if not general:
        return ordinary
    result = mul(ordinary, [comb(n, j) for j in range(n + 1)])
    assert all(c >= 0 for c in result)
    return result


def split_input(data: dict) -> tuple[int, set[int], set[int]]:
    """Validate a general labeled graph-tree and extract every edge split."""
    taxa = data["taxa"]
    if len(taxa) < 2 or len(set(taxa)) != len(taxa):
        raise ValueError("taxa must be a list of at least two distinct names")
    labels = data["labels"]
    if not labels:
        raise ValueError("at least one vertex is required")
    position = {x: i for i, x in enumerate(taxa)}
    seen = [x for block in labels.values() for x in block]
    if len(seen) != len(taxa) or set(seen) != set(taxa):
        raise ValueError("vertex labels must partition the taxa")
    vertices = set(labels)
    adj = {v: set() for v in vertices}
    edges = data["edges"]
    if len(edges) != len(vertices) - 1:
        raise ValueError("a tree must have one fewer edge than vertices")
    for u, v in edges:
        if u not in vertices or v not in vertices or u == v or v in adj[u]:
            raise ValueError("invalid edge")
        adj[u].add(v)
        adj[v].add(u)
    visited: set[str] = set()
    stack = [next(iter(vertices))]
    while stack:
        v = stack.pop()
        if v not in visited:
            visited.add(v)
            stack.extend(adj[v] - visited)
    if visited != vertices:
        raise ValueError("the graph must be connected")
    for v in vertices:
        if len(adj[v]) in (1, 2) and not labels[v]:
            raise ValueError("degree-one and degree-two vertices need nonempty labels")
    all_mask = (1 << len(taxa)) - 1
    full: set[int] = set()
    for u, v in edges:
        todo, reached = [u], {v}
        mask = 0
        while todo:
            w = todo.pop()
            if w in reached:
                continue
            reached.add(w)
            for x in labels[w]:
                mask |= 1 << position[x]
            todo.extend(adj[w] - reached)
        if mask & 1:
            mask = all_mask ^ mask
        if mask == 0 or mask == all_mask or mask in full:
            raise ValueError("the graph does not have distinct proper edge splits")
        full.add(mask)
    nontrivial = {s for s in full if 2 <= s.bit_count() <= len(taxa) - 2}
    return len(taxa), nontrivial, full


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("tree", type=Path, help="JSON general tree")
    parser.add_argument("--radius", type=int, help="also report a uniform-null ball probability")
    args = parser.parse_args()
    n, splits, full = split_input(json.loads(args.tree.read_text()))
    counts = distribution_from_splits(n, splits)
    result = {"taxa": n, "reference_edges": len(full), "reference_nontrivial_splits": len(splits),
              "null_model": "uniform over all original 1981 general tree isomorphism classes",
              "sphere_counts": counts, "total_trees": sum(counts)}
    if args.radius is not None:
        numerator = sum(counts[: max(0, args.radius + 1)])
        result["ball_probability"] = {"numerator": numerator, "denominator": sum(counts)}
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
