#!/usr/bin/env python3
"""Exact population reconstruction for the finite Bernoulli indel tree model.

Input contains leaf means and pair moments, encoded as integers or rational
strings. This implements the constructive identifiability theorem, not a
finite-sample phylogeny estimator. It rejects incompatible population data.
"""
from __future__ import annotations

import argparse
from fractions import Fraction as F
from itertools import combinations
import json
from math import log
from pathlib import Path


def attenuation(value):
    """Floating display of -log(value), without first rounding a tiny ratio to zero."""
    return log(value.denominator) - log(value.numerator)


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
        baseline = min(rows[i, j]["r"] for i, j in combinations(group, 2))
        unseen = set(group)
        blocks = []
        while unseen:
            first = min(unseen)
            block = {j for j in unseen if j == first or rows[first, j]["r"] > baseline}
            # A valid cophenetic matrix makes this relation an equivalence.
            if any(rows[i, j]["r"] <= baseline for i, j in combinations(block, 2)):
                raise ValueError("normalized length covariances are not cophenetic")
            if any(rows[i, j]["r"] != baseline for i in block for j in unseen - block):
                raise ValueError("inconsistent cross-clade covariance")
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
    if height[root] != 0 or mean[root].denominator != 1 or mean[root] <= 0:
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
        if children[child] and variance <= 0:
            raise ValueError("internal edges require positive offspring variance")
        if children[child] and height[child] != height[above] + variance / (growth * growth * mean[above]):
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

    # Suppress a degree-two root before assigning substitution edge lengths.
    graph = {v: set(children[v]) | ({parent[v]} if v in parent else set())
             for v in children}
    merged = None
    if len(children[root]) == 2:
        a, b = children[root]
        graph[a].remove(root)
        graph[b].remove(root)
        graph[a].add(b)
        graph[b].add(a)
        del graph[root]
        merged = frozenset((a, b))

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
                                           merges_root_edges=frozenset((a, b)) == merged))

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
                expected_lengths={v: str(mean[v]) for v in children},
                indel_edges=[dict(parent=a, child=b, survival=str(v["p"]), insertion=str(v["u"]))
                             for (a, b), v in sorted(edges.items())],
                substitution_edges=substitution_edges,
                substitution_paths=[dict(leaves=[i, j], rho_product=str(rho_path[i, j]),
                                         attenuation_distance=attenuation(rho_path[i, j]))
                                    for i, j in combinations(leaves, 2)],
                root_gauge="only the product of the two root-edge correlations is recovered"
                           if merged else "root has at least three children; individual correlations recoverable")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("moments", type=Path)
    args = parser.parse_args()
    print(json.dumps(reconstruct(json.loads(args.moments.read_text())), indent=2))


if __name__ == "__main__":
    main()
