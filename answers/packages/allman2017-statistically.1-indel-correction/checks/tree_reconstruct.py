#!/usr/bin/env python3
"""Exact population reconstruction for the finite Bernoulli indel tree model.

Input contains leaf means and pair moments, encoded as integers or rational
strings. This implements the constructive identifiability theorem, not a
finite-sample phylogeny estimator. It performs necessary compatibility checks;
these do not characterize all realizable input moment arrays.
"""
from __future__ import annotations

import argparse
from fractions import Fraction as F
from itertools import combinations
import json
from math import isqrt, log
from pathlib import Path


def attenuation(value):
    """Floating display of -log(value), without first rounding a tiny ratio to zero."""
    return log(value.denominator) - log(value.numerator)


def metric_tree(leaves, squared_paths):
    """Additive phylogeny in exact multiplicative coordinates.

    Edges carry exp(-2 length). The limb square root is rational here because
    A_ij = C_ij^2/(M_i M_j). Zero internal edges are contracted; a zero pendant
    edge is retained so every observed label remains a leaf.
    """
    graph, weight = {}, {}
    serial = 0

    def new_vertex():
        nonlocal serial
        while f"metric_internal_{serial}" in leaves or f"metric_internal_{serial}" in graph:
            serial += 1
        vertex = f"metric_internal_{serial}"
        serial += 1
        graph[vertex] = set()
        return vertex

    def add(a, b, value):
        if not 0 < value <= 1:
            raise ValueError("normalized sign moments do not factor on a nonnegative tree")
        graph.setdefault(a, set()).add(b)
        graph.setdefault(b, set()).add(a)
        weight[frozenset((a, b))] = value

    def remove(a, b):
        graph[a].remove(b)
        graph[b].remove(a)
        return weight.pop(frozenset((a, b)))

    def path(a, b):
        stack = [(a, None, [a])]
        while stack:
            at, previous, route = stack.pop()
            if at == b:
                return route
            stack.extend((nxt, at, route + [nxt]) for nxt in graph[at] - {previous})
        raise ValueError("disconnected metric reconstruction")

    def build(tips):
        if len(tips) == 2:
            add(*tips, squared_paths[tips[0], tips[1]])
            return
        tip, remaining = tips[-1], tips[:-1]
        candidates = [(squared_paths[i, tip] * squared_paths[tip, k] /
                       squared_paths[i, k], i, k)
                      for i, k in combinations(remaining, 2)]
        limb_fourth, i, k = max(candidates)
        top, bottom = isqrt(limb_fourth.numerator), isqrt(limb_fourth.denominator)
        if top * top != limb_fourth.numerator or bottom * bottom != limb_fourth.denominator:
            raise ValueError("nonrational limb in normalized sign moments")
        limb_square = F(top, bottom)
        if not 0 < limb_square <= 1:
            raise ValueError("normalized sign moments do not factor on a nonnegative tree")
        build(remaining)
        target = squared_paths[i, tip] / limb_square
        route, cumulative, center = path(i, k), F(1), None
        for a, b in zip(route, route[1:]):
            value = weight[frozenset((a, b))]
            following = cumulative * value
            if target == cumulative:
                center = a
                break
            if target == following:
                center = b
                break
            if following < target < cumulative:
                center = new_vertex()
                remove(a, b)
                add(a, center, target / cumulative)
                add(center, b, following / target)
                break
            cumulative = following
        if center is None:
            raise ValueError("normalized sign moments do not factor: attachment outside path")
        if center in leaves:
            # Preserve the endpoint label with a zero pendant edge.
            replacement = new_vertex()
            for neighbor in tuple(graph[center]):
                value = remove(center, neighbor)
                add(replacement, neighbor, value)
            add(center, replacement, F(1))
            center = replacement
        add(center, tip, limb_square)

    build(tuple(sorted(leaves)))
    while True:
        zero = next(((a, b) for a in graph for b in graph[a]
                     if a not in leaves and b not in leaves and
                     weight[frozenset((a, b))] == 1), None)
        if zero is None:
            break
        a, b = zero
        remove(a, b)
        for neighbor in tuple(graph[b]):
            add(a, neighbor, remove(b, neighbor))
        del graph[b]
    for i, j in combinations(leaves, 2):
        route, value = path(i, j), F(1)
        for a, b in zip(route, route[1:]):
            value *= weight[frozenset((a, b))]
        if value != squared_paths[i, j]:
            raise ValueError("normalized sign moments do not factor on the recovered tree")
    return graph, weight


def reconstruct(data):
    leaves = tuple(data["leaves"])
    if len(leaves) < 3 or len(set(leaves)) != len(leaves):
        raise ValueError("at least three distinct leaf labels are required")
    mean = {i: F(data["mean_length"][i]) for i in leaves}
    if any(v <= 0 for v in mean.values()):
        raise ValueError("leaf expected lengths must be positive")
    rows = {}
    for row in data["pairs"]:
        i, j = row["leaves"]
        if i == j or i not in mean or j not in mean or (i, j) in rows:
            raise ValueError("invalid or repeated pair")
        c, d = F(row["ss"]), F(row["qq"])
        if c <= 0:
            raise ValueError("positive cross-leaf sign moments are required")
        r = (F(row["ll"]) - mean[i] * mean[j]) / (mean[i] * mean[j])
        inverse_m = 1 + r - 2 * d / (c * c)
        if r < 0 or inverse_m <= 0:
            raise ValueError("incompatible LCA length moments")
        values = dict(c=c, r=r, m=1 / inverse_m,
                      b_i=F(row["ts"]) / c - mean[i] * (1 + r),
                      b_j=F(row["st"]) / c - mean[j] * (1 + r))
        rows[i, j] = values
        rows[j, i] = dict(values, b_i=values["b_j"], b_j=values["b_i"])
    if any((i, j) not in rows for i, j in combinations(leaves, 2)):
        raise ValueError("a moment record is required for every unordered leaf pair")

    children, descendants, parent, height = {}, {}, {}, {}
    serial = 0

    def cluster(group):
        nonlocal serial
        if len(group) == 1:
            node = group[0]
            children[node] = []
            descendants[node] = frozenset(group)
            return node
        node = f"internal_{serial}"
        while node in leaves:
            serial += 1
            node = f"internal_{serial}"
        serial += 1
        def label(i, j):
            return rows[i, j]["r"], rows[i, j]["m"]
        baseline = min(label(i, j) for i, j in combinations(group, 2))
        unseen = set(group)
        blocks = []
        while unseen:
            first = min(unseen)
            block = {j for j in unseen if j == first or label(first, j) > baseline}
            # A valid cophenetic matrix makes this relation an equivalence.
            if any(label(i, j) <= baseline for i, j in combinations(block, 2)):
                raise ValueError("lexicographic ancestral labels are not cophenetic")
            if any(label(i, j) != baseline for i in block for j in unseen - block):
                raise ValueError("inconsistent cross-clade ancestral label")
            blocks.append(tuple(sorted(block)))
            unseen -= block
        if len(blocks) < 2:
            raise ValueError("unresolved unary cluster")
        kids = [cluster(block) for block in blocks]
        children[node] = kids
        descendants[node] = frozenset(group)
        height[node] = baseline
        for child in kids:
            parent[child] = node
        witness = (blocks[0][0], blocks[1][0])
        mean[node] = rows[witness]["m"]
        for a, b in combinations(blocks, 2):
            for i in a:
                for j in b:
                    if rows[i, j]["m"] != mean[node]:
                        raise ValueError("inconsistent expected length for one LCA")
        return node

    root = cluster(tuple(sorted(leaves)))
    if height[root][0] != 0 or mean[root].denominator != 1 or mean[root] <= 0:
        raise ValueError("the root must have a fixed positive integer length")

    def b_at(node, leaf):
        child = next(c for c in children[node] if leaf in descendants[c])
        other = next(c for c in children[node] if c != child)
        witness = min(descendants[other])
        value = rows[leaf, witness]["b_i"]
        for j in descendants[node] - descendants[child]:
            if rows[leaf, j]["b_i"] != value:
                raise ValueError("inconsistent mixed-moment path intercept")
        return value

    edges = {}
    for child, above in parent.items():
        leaf = min(descendants[child])
        upper = b_at(above, leaf)
        lower = b_at(child, leaf) if children[child] else F(0)
        p = 1 - (upper - lower) * mean[child] / mean[leaf]
        growth = mean[child] / mean[above]
        u = growth - p
        variance = p * (1 - p) + u * (1 - u)
        if not (0 < p <= 1 and 0 <= u <= 1):
            raise ValueError("recovered survival/insertion lies outside the model")
        if children[child] and p == 1 and u == 0:
            raise ValueError("a pure-substitution internal edge should be contracted")
        if children[child] and height[child][0] != height[above][0] + variance / (growth * growth * mean[above]):
            raise ValueError("incompatible internal length-variance increment")
        edges[above, child] = dict(p=p, u=u, growth=growth)

    def ancestors(node):
        answer = [node]
        while node in parent:
            node = parent[node]
            answer.append(node)
        return answer

    def path_edges(i, stop):
        answer = []
        while i != stop:
            answer.append((parent[i], i))
            i = parent[i]
        return answer

    rho_path = {}
    for i, j in combinations(leaves, 2):
        j_above = set(ancestors(j))
        lca = next(v for v in ancestors(i) if v in j_above)
        for tip, field in ((i, "b_i"), (j, "b_j")):
            path_growth, intercept = F(1), F(0)
            for e in path_edges(tip, lca):
                intercept += path_growth * (1 - edges[e]["p"])
                path_growth *= edges[e]["growth"]
            if intercept != rows[i, j][field]:
                raise ValueError("mixed moments do not compose along the recovered path")
        survival = F(1)
        for edge in path_edges(i, lca) + path_edges(j, lca):
            survival *= edges[edge]["p"]
        rho = rows[i, j]["c"] / (mean[lca] * survival)
        if not (0 < rho <= 1):
            raise ValueError("recovered path correlation lies outside (0,1]")
        rho_path[i, j] = rho_path[j, i] = rho

    # The indel quotient can hide pure-substitution branches. Recover a separate
    # unrooted topology from C_ij^2/(M_i M_j) = product (p*rho)^2/(p+u), then
    # assign the corrected substitution correlations to that topology.
    normalized = {(i, j): rows[i, j]["c"] ** 2 / (mean[i] * mean[j])
                  for i in leaves for j in leaves if i != j}
    graph, raw_weights = metric_tree(leaves, normalized)

    def branch_leaf(vertex, neighbor):
        stack = [(neighbor, vertex)]
        while stack:
            at, previous = stack.pop()
            if at in leaves:
                return at
            stack.extend((nxt, at) for nxt in sorted(graph[at] - {previous}, reverse=True))
        raise ValueError("branch has no observed leaf")

    substitution_edges = []
    for a in sorted(graph):
        for b in sorted(graph[a]):
            if a >= b:
                continue
            if a in leaves or b in leaves:
                tip, center = (a, b) if a in leaves else (b, a)
                branches = sorted(graph[center] - {tip})
                if len(branches) < 2:
                    raise ValueError("unary vertex in suppressed tree")
                j, k = (branch_leaf(center, x) for x in branches[:2])
                square = rho_path[tip, j] * rho_path[tip, k] / rho_path[j, k]
            else:
                left = [branch_leaf(a, x) for x in sorted(graph[a] - {b})[:2]]
                right = [branch_leaf(b, x) for x in sorted(graph[b] - {a})[:2]]
                if len(left) != 2 or len(right) != 2:
                    raise ValueError("unary vertex in suppressed tree")
                i, j = left
                k, ell = right
                square = rho_path[i, k] * rho_path[j, ell] / (rho_path[i, j] * rho_path[k, ell])
            if not (0 < square <= 1):
                raise ValueError("incompatible substitution edge correlation")
            substitution_edges.append(dict(vertices=[a, b], rho_squared=str(square),
                                           attenuation_length=attenuation(square) / 2,
                                           normalized_sign_weight=str(raw_weights[frozenset((a, b))])))

    edge_squares = {frozenset(row["vertices"]): F(row["rho_squared"])
                    for row in substitution_edges}
    for i, j in combinations(leaves, 2):
        stack = [(i, None, F(1))]
        recovered_square = None
        while stack:
            at, previous, value = stack.pop()
            if at == j:
                recovered_square = value
                break
            stack.extend((nxt, at, value * edge_squares[frozenset((at, nxt))])
                         for nxt in graph[at] - {previous})
        if recovered_square != rho_path[i, j] ** 2:
            raise ValueError("substitution moments do not factor on the recovered tree")

    return dict(status="exact population reconstruction; no finite-sample guarantee",
                root=root, ancestral_length=int(mean[root]),
                children=children,
                topology_scope="rooted indel quotient: pure-substitution internal edges contracted",
                expected_lengths={v: str(mean[v]) for v in children},
                indel_edges=[dict(parent=a, child=b, survival=str(v["p"]), insertion=str(v["u"]))
                             for (a, b), v in sorted(edges.items())],
                substitution_edges=substitution_edges,
                substitution_paths=[dict(leaves=[i, j], rho_product=str(rho_path[i, j]),
                                         attenuation_distance=attenuation(rho_path[i, j]))
                                    for i, j in combinations(leaves, 2)],
                root_gauge="root position inside a pure-substitution component and a degree-two root split are not identified",
                substitution_topology_scope="unrooted tree with degree-two root suppressed and full-identity internal edges contracted")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("moments", type=Path)
    args = parser.parse_args()
    print(json.dumps(reconstruct(json.loads(args.moments.read_text())), indent=2))


if __name__ == "__main__":
    main()
