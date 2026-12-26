#!/usr/bin/env python3
"""Compare the virtual-tree correction with direct labelled-copy enumeration."""
from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import combinations, product
from math import prod
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'src'))
from weighted_quartets import GeneTree, edge


def oracle(tree):
    @cache
    def path(start, end):
        parents = {start: None}
        agenda = [start]
        for u in agenda:
            if u == end:
                break
            for v in tree.adj[u]:
                if v not in parents:
                    parents[v] = u
                    agenda.append(v)
        path_nodes = [end]
        while path_nodes[-1] != start:
            path_nodes.append(parents[path_nodes[-1]])
        return path_nodes[::-1]

    def pairs(a, b, c, d):
        left, right = path(a, b), path(c, d)
        if set(left) & set(right):
            return None
        # Unique shortest connector between the two disjoint subpaths.
        inside = min((path(x, y) for x in left for y in right), key=len)
        return left, right, inside

    def factors(path_nodes, branch_weights):
        return prod(branch_weights[edge(u, v)] for u, v in zip(path_nodes, path_nodes[1:]))

    def brute(coloring, support):
        result = F(0)
        for quartet in combinations(tree.species, 4):
            if len({tree.species[x] for x in quartet}) != 4:
                continue
            cols = [coloring.get(tree.species[x]) for x in quartet]
            if None in cols:
                continue
            counts = Counter(cols)
            if sorted(counts.values()) != [1, 1, 2]:
                continue
            repeated = next(c for c, n in counts.items() if n == 2)
            a, b = [x for x, c in zip(quartet, cols) if c != repeated]
            c, d = [x for x, c in zip(quartet, cols) if c == repeated]
            evaluated = pairs(a, b, c, d)
            if evaluated is None:
                continue
            left, right, inside = evaluated
            reliability = 1 - factors(inside, tree.failure) if support else 1
            result += (prod(tree.prior[x] for x in quartet) * reliability
                       * factors(left, tree.pendant) * factors(right, tree.pendant))
        return result

    return pairs, brute


def random_gene_tree(size, rng, nonuniform):
    adj = [{1, 2, 3}, {0}, {0}, {0}]
    for _ in range(size - 3):
        if rng.randrange(3):
            u, v = rng.choice([(u, v) for u in range(len(adj)) for v in adj[u] if u < v])
            anc, copy = len(adj), len(adj) + 1
            adj[u].remove(v)
            adj[v].remove(u)
            adj[u].add(anc)
            adj[v].add(anc)
            adj.extend([{u, v, copy}, {anc}])
        else:
            u = rng.choice([u for u in range(len(adj)) if len(adj[u]) > 1])
            adj[u].add(len(adj))
            adj.append({u})
    leaves = [u for u, adj_u in enumerate(adj) if len(adj_u) == 1]
    names = 'ABCDEFGH'
    labels = {u: names[i % len(names)] for i, u in enumerate(rng.sample(leaves, len(leaves)))}
    edges = {(u, v) for u in range(len(adj)) for v in adj[u] if u < v}
    failure = {e: rng.choice([F(0), F(1, 4), F(2, 3), F(1)]) for e in edges}
    factors = [F(1, 2), F(3, 4), F(1), F(1)]
    if not nonuniform:
        factors.append(F(0))
    pendant = {e: rng.choice(factors) for e in edges}
    weights = None
    if nonuniform:
        raw = {u: rng.randrange(1, 8) for u in sorted(labels)}
        totals = Counter()
        for u, s in labels.items():
            totals[s] += raw[u]
        weights = {u: F(raw[u], totals[s]) for u, s in labels.items()}
    return GeneTree([sorted(row) for row in adj], labels, failure, pendant, weights)


rng = Random(851)
checks = 0
for size in (8, 9, 11, 16):
    for sample in range(6):
        gene = random_gene_tree(size, rng, nonuniform=sample % 2 == 1)
        _, brute = oracle(gene)
        for _ in range(12):
            coloring = {s: rng.randrange(3) for s in sorted(set(gene.species.values())) if rng.randrange(5)}
            for support in (False, True):
                assert gene.score_tripartition(coloring, support) == brute(coloring, support)
                checks += 1


def example_family():
    adj = []
    species = {}
    names = {}

    def visit(node, parent=None, tag=''):
        u = len(adj)
        adj.append([])
        names[tag] = u
        if parent is not None:
            adj[u].append(parent)
            adj[parent].append(u)
        if isinstance(node, str):
            species[u] = node
        else:
            visit(node[0], u, tag + '0')
            visit(node[1], u, tag + '1')

    tree = ((('A', 'B'), ('C', 'D')),
            ((('A', 'A'), ('C', 'C')), (('B', 'B'), ('D', 'D'))))
    visit(tree)
    zero_failure = {edge(u, v): F(0) for u, neighbors in enumerate(adj) for v in neighbors}
    unit_pendant = {key: F(1) for key in zero_failure}
    duplication_nodes = {names[s] for s in ('', '1', '100', '101', '110', '111')}
    return GeneTree(adj, species, zero_failure, unit_pendant), duplication_nodes


gene, duplication_nodes = example_family()
pairs, brute = oracle(gene)
copy_by_species = {s: [u for u, label in gene.species.items() if label == s] for s in 'ABCD'}
truth = [('A', 'B', 'C', 'D'), ('A', 'C', 'B', 'D'), ('A', 'D', 'B', 'C')]
normalized = []
pl = []
for order in truth:
    a, b, c, d = order
    colors = {a: 0, b: 1, c: 2, d: 2}
    normalized.append(gene.score_tripartition(colors))
    assert normalized[-1] == brute(colors, support=True)
    classes = set()
    for quartet in product(*(copy_by_species[label] for label in order)):
        evaluated = pairs(*quartet)
        if evaluated is None:
            continue
        if any(gene.lca(gene.lca(x, y), z) in duplication_nodes
               for x, y, z in combinations(quartet, 3)):
            continue
        _, _, connector = evaluated
        classes.add(gene.lca(connector[0], connector[-1]))
    pl.append(len(classes))
assert pl == [1, 0, 0]
assert normalized == [F(17, 81), F(56, 81), F(8, 81)]
assert gene.score_tripartition({'A': 0, 'B': 1, 'D': 2, 'absent': 2}) == 0

print(f'PASS: {checks} exact tripartition comparisons with direct copy enumeration.')
print('      normalized/PL reversal and missing-species abstention.')
