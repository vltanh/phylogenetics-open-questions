#!/usr/bin/env python3
"""Estimate one rooted species topology from complete unrooted Newick trees."""

import argparse
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from math import isfinite, isqrt
from pathlib import Path
import sys

UPSTREAM = Path(__file__).resolve().with_name("qr_star_margin")
PINS = {
    "root_margin.py": "765c639034d47a87fd23dcb6119b96dd7bbad29c92b0ef23c3be564aadf3b218",
    "tables.json": "d9fedebcbd9eab2c4a3c248cb7f78d9e1b28538ffb9197669a64205194f0cf4d",
}
for name, digest in PINS.items():
    if sha256((UPSTREAM / name).read_bytes()).hexdigest() != digest:
        raise ValueError(f"Unexpected version of {UPSTREAM / name}")
sys.path.insert(0, str(UPSTREAM))

from root_margin import Tree, load_tables, outcome, tokens


ROOT_LEAF = -1


def connect(graph, a, b):
    graph.setdefault(a, set()).add(b)
    graph.setdefault(b, set()).add(a)


def edge(a, b):
    return tuple(sorted((a, b)))


def component(graph, vertex, blocked):
    stack = [(vertex, blocked)]
    while stack:
        v, parent = stack.pop()
        yield v
        stack.extend((u, v) for u in graph[v] if u != parent)


def oriented(graph, root):
    parents = {root: None}
    order = [root]
    for v in order:
        for child in sorted(graph[v]):
            if child != parents[v]:
                parents[child] = v
                order.append(child)
    return parents, order


def centroid(graph):
    parents, order = oriented(graph, min(graph))
    sizes = {}
    for v in reversed(order):
        sizes[v] = 1 + sum(sizes[w] for w in graph[v] if w != parents[v])

    def largest_side(v):
        return max([len(graph) - sizes[v]] + [sizes[w] for w in graph[v] if w != parents[v]])

    return min(graph, key=lambda v: (largest_side(v), v))


def locate(graph, labels, new, triple):
    active = {v: set(neighbors) for v, neighbors in graph.items()}
    parent, _ = oriented(graph, ROOT_LEAF)
    while sum(map(len, active.values())) > 2:
        v = centroid(active)
        direction_a, direction_b = sorted(graph[v] - {parent[v]})
        a = min(labels[u] for u in component(graph, direction_a, v) if u in labels)
        b = min(labels[u] for u in component(graph, direction_b, v) if u in labels)
        branch = {new: parent[v], b: direction_a, a: direction_b}[triple(new, a, b)]
        if branch not in active[v]:
            return min(edge(u, w) for u in active for w in active[u])
        keep = {*component(active, branch, v), v}
        active = {u: active[u] & keep for u in keep}
    return next(edge(v, u) for v in active for u in active[v])


def canonical(tree):
    if not isinstance(tree, (list, tuple)):
        return tree
    return tuple(sorted(map(canonical, tree), key=repr))


def restrict(tree, kept):
    if not isinstance(tree, tuple):
        return tree if tree in kept else None
    children = tuple(x for child in tree if (x := restrict(child, kept)) is not None)
    if len(children) == 2:
        return canonical(children)
    return children[0] if children else None


def outgroup(tree, query):
    triple = restrict(tree, set(query))
    return next(x for x in triple if not isinstance(x, tuple))


def read_newick(text):
    """Read complete binary unrooted trees, suppressing an optional root of degree two."""
    data = iter(tokens(text))
    token = next(data, None)
    trees = []
    while token is not None:
        adjacency, labels = {}, {}
        parents = []
        root = None
        while True:
            if token == '(' or isinstance(token, tuple):
                node = len(adjacency)
                adjacency[node] = set()
                if parents:
                    connect(adjacency, node, parents[-1])
                elif root is None:
                    root = node
                else:
                    raise ValueError("Expected the end of the Newick tree")
                if token == '(':
                    parents.append(node)
                    token = next(data, None)
                    continue
                if not token[1]:
                    raise ValueError("Empty taxon label")
                labels[node] = token[1]
                token = next(data, None)
            else:
                raise ValueError(f"Expected a Newick subtree, got {token!r}")
            while True:
                if token == ':':
                    length = next(data, None)
                    if not isinstance(length, tuple):
                        raise ValueError("Expected a Newick branch length")
                    try:
                        value = float(length[1])
                    except ValueError as exc:
                        raise ValueError("Invalid Newick branch length") from exc
                    if not isfinite(value) or value < 0:
                        raise ValueError("Newick branch lengths must be finite and nonnegative")
                    token = next(data, None)
                if not parents:
                    if token != ';':
                        raise ValueError("Expected a semicolon at the end of the Newick tree")
                    token = next(data, None)
                    break
                if token == ',':
                    token = next(data, None)
                    break
                if token != ')':
                    raise ValueError("Expected a comma or closing parenthesis in Newick")
                node = parents.pop()
                token = next(data, None)
                if isinstance(token, tuple):
                    token = next(data, None)
            if not parents and root == node:
                break
        if root not in labels and len(adjacency[root]) == 2:
            left, right = adjacency.pop(root)
            adjacency[left].remove(root)
            adjacency[right].remove(root)
            connect(adjacency, left, right)
        tree = Tree(adjacency, labels)
        tree.validate()
        trees.append(tree)
    return trees


def reconstruct(taxa, triple):
    taxa = tuple(sorted(taxa))
    if len(taxa) < 3 or len(set(taxa)) != len(taxa):
        raise ValueError("At least three distinct taxa are required")
    labels = {0: taxa[0], 1: taxa[1]}
    graph = {}
    for leaf in (ROOT_LEAF, 0, 1):
        connect(graph, leaf, 2)
    for taxon in taxa[2:]:
        a, b = locate(graph, labels, taxon, triple)
        new_vertex = max(graph) + 1
        leaf = new_vertex + 1
        graph[a].remove(b)
        graph[b].remove(a)
        connect(graph, new_vertex, a)
        connect(graph, new_vertex, b)
        connect(graph, new_vertex, leaf)
        labels[leaf] = taxon

    root = next(iter(graph[ROOT_LEAF]))
    parents, order = oriented(graph, ROOT_LEAF)
    subtrees = {}
    for node in reversed(order[1:]):
        if node in labels:
            label = labels[node]
            subtrees[node] = (label, repr(label))
        else:
            left, right = sorted(
                (subtrees.pop(child) for child in graph[node] if child != parents[node]),
                key=lambda subtree: subtree[1],
            )
            subtrees[node] = ((left[0], right[0]), f"({left[1]}, {right[1]})")
    return subtrees[root][0]


def quintet_from_counts(counts, records, margin):
    m = sum(counts)
    p, q = margin.numerator, margin.denominator

    def cost(row):
        terms = [0]
        terms.extend(q * abs(counts[i] - counts[j]) for i, j in row["equal_pairs"])
        terms.extend(p*m + q*(counts[j] - counts[i]) for i, j in row["greater_pairs"])
        return max(terms)

    return canonical(min(records, key=cost)["tree"])


def estimate(genes, margin=None):
    if not genes:
        raise ValueError("At least one gene tree is required")
    for gene in genes:
        gene.validate()
    taxa = tuple(sorted(genes[0].taxa))
    if any(gene.taxa != genes[0].taxa for gene in genes):
        raise ValueError("All gene trees must contain the same five or more taxa")
    margin = Fraction(1, isqrt(isqrt(len(genes)))) if margin is None else Fraction(margin)
    if margin <= 0:
        raise ValueError("Margin must be positive")
    records, _, topology_index = load_tables()
    used = {}
    calls = 0

    def answer(x, a, b):
        nonlocal calls
        calls += 1
        triple = {x, a, b}
        padding = [t for t in taxa if t not in triple][:2]
        quintet = tuple(sorted(triple | set(padding)))
        if quintet not in used:
            hist = Counter(outcome(gene, quintet, topology_index) for gene in genes)
            counts = tuple(hist[i] for i in range(15))
            used[quintet] = quintet_from_counts(counts, records, margin)
        renamed = {t: i for i, t in enumerate(quintet)}
        return quintet[outgroup(used[quintet], (renamed[t] for t in triple))]

    return reconstruct(taxa, answer), calls, len(used)


def newick(tree):
    parts = []
    stack = [(tree, False)]
    while stack:
        item, punctuation = stack.pop()
        if punctuation:
            parts.append(item)
        elif isinstance(item, tuple):
            left, right = item
            parts.append("(")
            stack.extend(((")", True), (right, False), (",", True), (left, False)))
        else:
            parts.append("'" + item.replace("'", "''") + "'")
    return "".join(parts)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("gene_trees", type=Path, help="Complete unrooted gene trees in Newick")
    parser.add_argument("--margin", type=Fraction, help="Optional positive rational order margin")
    args = parser.parse_args()
    result, queries, quintets = estimate(read_newick(args.gene_trees.read_text()), args.margin)
    print(newick(result) + ";")
    print(f"{queries} triple queries, {quintets} distinct quintets", file=sys.stderr)
