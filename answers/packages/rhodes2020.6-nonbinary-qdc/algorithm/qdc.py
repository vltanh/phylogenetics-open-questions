#!/usr/bin/env python3
"""Nonbinary QDC with a one-sided, coordinatewise confidence cutoff.

The core accepts exact rational cutoffs.  ``confidence_radius`` supplies the
Hoeffding calibration used in the paper.  No independence between quartets
from the same gene is required.  Gene trees themselves must be independent,
and the whole taxon-omission pattern must be independent of all genealogies.

Run ``python algorithm/qdc.py --demo`` from this question's directory.
"""

from __future__ import annotations

import argparse
import json
import math
from fractions import Fraction
from itertools import combinations


def confidence_radius(observations: int, quartet_count: int, delta: float) -> float:
    """Simultaneous radius for all three coordinates of every quartet."""
    if observations <= 0 or quartet_count <= 0 or not 0 < delta < 1:
        raise ValueError("positive counts and 0 < delta < 1 are required")
    return math.sqrt(math.log(6 * quartet_count / delta) / (2 * observations))


def call_set(frequencies, radius):
    """Return indices above 1/3 + radius. Empty means an unresolved call.

    More than one index signals a model/confidence-event conflict. Such an
    input is not silently given a binary resolution.
    """
    if len(frequencies) != 3 or radius < 0:
        raise ValueError("three frequencies and a nonnegative radius are required")
    threshold = Fraction(1, 3) + radius
    return frozenset(i for i, value in enumerate(frequencies) if value > threshold)


def quartet_matchings(quartet):
    a, b, c, d = quartet
    return (((a, b), (c, d)), ((a, c), (b, d)), ((a, d), (b, c)))


def distance_from_calls(taxa, calls):
    """Rhodes' distance: stars separate all six pairs, with weight ONE.

    ``calls`` must have exactly one entry for every sorted four-taxon set.
    An entry is an empty set (star) or a singleton resolution in {0,1,2}.
    """
    taxa = tuple(sorted(taxa))
    if len(taxa) < 4:
        raise ValueError("at least four taxa are required")
    quartets = tuple(combinations(taxa, 4))
    if set(calls) != set(quartets):
        raise ValueError("one call per four-taxon set is required")
    distance = {(x, y): 2 * len(taxa) - 4 for x, y in combinations(taxa, 2)}
    for q in quartets:
        selected = frozenset(calls[q])
        if len(selected) > 1 or not selected <= {0, 1, 2}:
            raise ValueError("conflicting calls: more than one resolution exceeds the cutoff")
        together = set()
        if selected:
            together = {tuple(sorted(pair)) for pair in quartet_matchings(q)[next(iter(selected))]}
        for pair in combinations(q, 2):
            if pair not in together:
                distance[pair] += 2
    return {x: {y: (0 if x == y else distance[tuple(sorted((x, y)))]) for y in taxa}
            for x in taxa}


def _path(tree, start, end):
    stack = [(start, None, [start])]
    while stack:
        node, parent, path = stack.pop()
        if node == end:
            return path
        stack.extend((neighbor, node, path + [neighbor]) for neighbor in tree[node]
                     if neighbor != parent)
    raise ValueError("disconnected tree")


def tree_distance(tree, start, end):
    path = _path(tree, start, end)
    return sum(tree[u][v] for u, v in zip(path, path[1:]))


def additive_tree(distance):
    """Exact additive phylogeny, allowing vertices of arbitrary degree.

    Fractions are used throughout. Nonadditive inputs raise ValueError;
    unlike binary NJ on tied inputs, a true star remains a star. A final
    distance check is part of the algorithm, not a statistical guarantee.
    """
    taxa = tuple(sorted(distance))
    if len(taxa) < 2 or any(set(distance[x]) != set(taxa) for x in taxa):
        raise ValueError("a complete distance matrix on at least two taxa is required")
    d = {x: {y: Fraction(distance[x][y]) for y in taxa} for x in taxa}
    if any(d[x][x] != 0 or d[x][y] != d[y][x] or (x != y and d[x][y] <= 0)
           for x in taxa for y in taxa):
        raise ValueError("the matrix must be symmetric, zero-diagonal, and positive off-diagonal")
    used = set(taxa)
    serial = -1

    def fresh():
        nonlocal serial
        while serial in used:
            serial -= 1
        value = serial
        used.add(value)
        serial -= 1
        return value

    def connect(tree, u, v, weight):
        if weight <= 0:
            raise ValueError("this implementation requires strictly positive tree edges")
        tree.setdefault(u, {})[v] = weight
        tree.setdefault(v, {})[u] = weight

    def build(leaves):
        if len(leaves) == 2:
            a, b = leaves
            tree = {}
            connect(tree, a, b, d[a][b])
            return tree
        x, rest = leaves[-1], leaves[:-1]
        limb, a, b = min(((d[a][x] + d[b][x] - d[a][b]) / 2, a, b)
                         for a, b in combinations(rest, 2))
        if limb <= 0:
            raise ValueError("no positive pendant edge: input is not a supported tree metric")
        offset = d[a][x] - limb
        if not 0 <= offset <= d[a][b]:
            raise ValueError("invalid attachment point")
        tree = build(rest)
        path = _path(tree, a, b)
        traversed = Fraction(0)
        attachment = None
        for u, v in zip(path, path[1:]):
            length = tree[u][v]
            if offset == traversed:
                attachment = u
                break
            if traversed < offset < traversed + length:
                attachment = fresh()
                del tree[u][v]
                del tree[v][u]
                connect(tree, u, attachment, offset - traversed)
                connect(tree, attachment, v, traversed + length - offset)
                break
            traversed += length
        if attachment is None and offset == traversed:
            attachment = path[-1]
        if attachment is None or attachment in taxa:
            raise ValueError("invalid attachment or zero pendant edge")
        connect(tree, attachment, x, limb)
        return tree

    tree = build(taxa)
    if any(tree_distance(tree, a, b) != d[a][b] for a, b in combinations(taxa, 2)):
        raise ValueError("quartet calls do not produce an additive distance")
    return tree


def tree_splits(tree, taxa):
    """Nontrivial splits; the side containing the smallest taxon is omitted."""
    taxa = frozenset(taxa)
    anchor = min(taxa)
    result = set()
    for u in tree:
        for v in tree[u]:
            if u >= v:
                continue
            side = set()
            stack = [(u, v)]
            while stack:
                node, parent = stack.pop()
                if node in taxa:
                    side.add(node)
                stack.extend((n, node) for n in tree[node] if n != parent)
            if anchor in side:
                side = set(taxa) - side
            if 2 <= len(side) <= len(taxa) - 2:
                result.add(tuple(sorted(side)))
    return tuple(sorted(result))


def infer_from_counts(taxa, counts, delta=0.05):
    """Infer a nonbinary tree from quartet-count triples, or report conflict.

    The error probability delta controls all local calls simultaneously.
    Exact global recovery additionally needs every positive quartet gap to
    exceed three times its radius. A returned tree alone does not certify
    that this unknown separation condition holds.
    """
    taxa = tuple(sorted(taxa))
    required = tuple(combinations(taxa, 4))
    if set(counts) != set(required):
        raise ValueError("provide count triples for every four-taxon set")
    calls = {}
    radii = {}
    for q, values in counts.items():
        if len(values) != 3 or any(not isinstance(x, int) or x < 0 for x in values):
            raise ValueError("each quartet needs three nonnegative integer counts")
        total = sum(values)
        if total == 0:
            raise ValueError("an unsampled quartet cannot be called a biological star")
        radii[q] = confidence_radius(total, len(required), delta)
        calls[q] = call_set([Fraction(v, total) for v in values], radii[q])
    d = distance_from_calls(taxa, calls)
    tree = additive_tree(d)
    return {"splits": tree_splits(tree, taxa), "distance": d, "calls": calls,
            "radii": radii, "tree": tree}


def demo():
    # A genuine five-taxon star. Equal counts remain unresolved; no binary
    # resolution is inserted merely to satisfy a tree-builder's output type.
    taxa = range(5)
    counts = {q: (2000, 2000, 2000) for q in combinations(taxa, 4)}
    result = infer_from_counts(taxa, counts)
    return {"taxa": list(taxa), "nontrivial_splits": result["splits"],
            "quartets_called_star": sum(not c for c in result["calls"].values()),
            "distance": result["distance"],
            "internal_degrees": sorted(len(adj) for v, adj in result["tree"].items() if v < 0)}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--demo", action="store_true", help="show exact five-taxon star recovery")
    args = parser.parse_args()
    if args.demo:
        print(json.dumps(demo(), indent=2))
    else:
        parser.error("use --demo or import infer_from_counts")
