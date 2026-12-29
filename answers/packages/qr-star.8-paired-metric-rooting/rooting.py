"""Root a supplied binary species tree using path lengths on unrooted gene trees."""
import argparse
from itertools import combinations
from math import isfinite
from pathlib import Path

import numpy as np
from treeswift import read_tree_newick


def edge(u, v):
    return (u, v) if u < v else (v, u)


def adjacency(edges):
    tree = {}
    for u, v in edges:
        tree.setdefault(u, set()).add(v)
        tree.setdefault(v, set()).add(u)
    return tree


def component(tree, start, parent):
    todo = [(start, parent)]
    edges = set()
    leaves = []
    while todo:
        u, v = todo.pop()
        edges.add(edge(u, v))
        if len(tree[u]) == 1:
            leaves.append(u)
        todo.extend((w, u) for w in tree[u] if w != v)
    return edges, min(leaves)


def choose_outgroup(distances, taxa, eta=None, disjoint=False):
    """Vote among possible outgroups on each pair of loci. Ties use taxon order."""
    x, y, z = taxa
    xy, xz, yz = distances(x, y), distances(x, z), distances(y, z)
    C = np.array([xy-xz, xy-yz, xz-yz])
    m = C.shape[1]
    if disjoint:
        i = np.arange(0, m-1, 2)
        j = i+1
    else:
        i, j = np.triu_indices(m, 1)
    values = np.abs(C[:, i] - C[:, j])
    if eta is None:
        score = np.bincount(values.argmin(axis=0), minlength=3)
    else:
        score = (values <= 4*eta).sum(axis=1)
    return taxa[score.argmax()]


def locate(edges, distances, eta=None, disjoint=False):
    """Leaves are 0 to n-1. Negative integers label internal vertices."""
    tree = adjacency(edges)
    candidates = set(edges)
    arms = {v: [component(tree, u, v) for u in sorted(neighbors)]
            for v, neighbors in tree.items() if len(neighbors) == 3}
    while len(candidates) > 1:
        def balance(v):
            return max(len(part & candidates) for part, _ in arms[v]), v
        vertex = min((v for v in arms if any(v in e for e in candidates)), key=balance)
        taxa = sorted(leaf for _, leaf in arms[vertex])
        out = choose_outgroup(distances, taxa, eta, disjoint)
        direction = next(part for part, leaf in arms[vertex] if leaf == out)
        remaining = candidates & direction
        if not remaining:
            return min(candidates)
        assert len(remaining) <= (len(candidates)+1)//2
        candidates = remaining
    return next(iter(candidates))


def newick(tree, names, root):
    def visit(u, v):
        if len(tree[u]) == 1:
            return names[u]
        return '(' + ','.join(visit(w, u) for w in sorted(tree[u] - {v})) + ')'
    a, b = root
    return '(' + visit(a, b) + ',' + visit(b, a) + ');'


def parse_species(species):
    S = read_tree_newick(species)
    names = sorted(leaf.label for leaf in S.traverse_leaves())
    n = len(names)
    if (n < 3 or len(set(names)) != n or
            any(not x or not all(c.isalnum() or c in '._-' for c in x) for x in names)):
        raise ValueError("Use unique simple taxon labels and at least three taxa")
    internal = iter(range(-1, -n-1, -1))
    ids = {v: names.index(v.label) if v.is_leaf() else next(internal)
           for v in S.traverse_preorder()}
    E = {edge(ids[v], ids[v.parent]) for v in ids if v.parent is not None}
    if len(S.root.children) == 2:
        u, v = [ids[w] for w in S.root.children]
        E = {e for e in E if ids[S.root] not in e} | {edge(u, v)}
    T = adjacency(E)
    if any(len(T[v]) != (1 if v >= 0 else 3) for v in T):
        raise ValueError("The unrooted species topology must be binary")
    return names, E


def root_from_newick(species, genes, eta=None, disjoint=False):
    if eta is not None and (not isfinite(eta) or eta < 0):
        raise ValueError("eta must be finite and nonnegative")
    names, E = parse_species(species)
    samples = []
    for row in genes:
        if not row.strip():
            continue
        gene = read_tree_newick(row.strip())
        if sorted(v.label for v in gene.traverse_leaves()) != names:
            raise ValueError("Gene and species labels must coincide")
        for v in gene.traverse_preorder():
            if v.parent is not None and (v.edge_length is None or v.edge_length < 0 or not isfinite(v.edge_length)):
                raise ValueError("Every gene edge needs a finite nonnegative length")
        leaves = {v.label: v for v in gene.traverse_leaves()}
        samples.append((gene, [leaves[x] for x in names]))
    if len(samples) < 2:
        raise ValueError("Need at least two gene metrics")

    def distances(i, j):
        d = np.array([g.distance_between(nodes[i], nodes[j]) for g, nodes in samples])
        if not np.isfinite(d).all():
            raise ValueError("Nonfinite path length")
        return d

    return newick(adjacency(E), names, locate(E, distances, eta, disjoint))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('species', type=Path, help='one binary Newick species tree')
    parser.add_argument('genes', type=Path, help='one Newick gene tree with lengths per line')
    parser.add_argument('--eta', type=float, help='use threshold 4 eta instead of nearest contrast')
    parser.add_argument('--disjoint', action='store_true', help='use consecutive disjoint locus pairs')
    args = parser.parse_args()
    print(root_from_newick(args.species.read_text().strip(), args.genes.read_text().splitlines(),
                           args.eta, args.disjoint))
