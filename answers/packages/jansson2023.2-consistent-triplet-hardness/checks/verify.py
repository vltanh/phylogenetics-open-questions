#!/usr/bin/env python3
"""Independent exhaustive audit using literal unordered rooted trees.

No Lean program, cluster predicate, or assumed pair-LCA inequality is evaluated.
Trees are generated recursively from set partitions; a triplet is evaluated by
walking the child pointers. All graph instances on the selected vertex sets are
then compared with independently enumerated colorings.
"""

from __future__ import annotations

from collections import Counter
from functools import cache
from itertools import combinations, product
import argparse
import json
from pathlib import Path


@cache
def partitions(items: tuple[int, ...]):
    if not items:
        return ((),)
    x, rest = items[0], items[1:]
    out = []
    for p in partitions(rest):
        out.append(((x,),) + p)
        for i, block in enumerate(p):
            new = p[:i] + ((x,) + block,) + p[i + 1 :]
            out.append(tuple(sorted(new)))
    return tuple(out)


@cache
def trees(items: tuple[int, ...], internal: int):
    if len(items) == 1:
        return (items[0],) if internal == 0 else ()
    if internal <= 0 or internal >= len(items):
        return ()
    out = []
    for blocks in partitions(items):
        if len(blocks) < 2:
            continue
        options = [range(len(b)) if len(b) > 1 else (0,) for b in blocks]
        for allocation in product(*options):
            if sum(allocation) != internal - 1:
                continue
            choices = [trees(b, q) for b, q in zip(blocks, allocation)]
            if all(choices):
                out.extend(product(*choices))
    return tuple(out)


def leaf_paths(tree, path=()):
    if isinstance(tree, int):
        return {tree: path}, []
    leaves, nodes = {}, [path]
    for i, child in enumerate(tree):
        sub, below = leaf_paths(child, path + (i,))
        leaves.update(sub)
        nodes.extend(below)
    return leaves, nodes


def lca_path(x, y):
    j = 0
    while j < min(len(x), len(y)) and x[j] == y[j]:
        j += 1
    return x[:j]


def displayed(paths, a, b, c):
    ab, ac = lca_path(paths[a], paths[b]), lca_path(paths[a], paths[c])
    return len(ab) > len(ac) and ab[: len(ac)] == ac


def input_triplets(edges):
    return tuple(t for u, v in edges for t in ((2*u, 2*u+1, 2*v), (2*v, 2*v+1, 2*u)))


def cuts(edges, n, k):
    return max(sum(c[u] != c[v] for u, v in edges) for c in product(range(k), repeat=n))


def star_tree(colors):
    return tuple(tuple(t for v, c in enumerate(colors) if c == i for t in (2*v, 2*v+1))
                 for i in sorted(set(colors)))


def run(max_vertices=4):
    counts = Counter()
    for n in range(2, max_vertices + 1):
        edge_list = tuple(combinations(range(n), 2))
        # Through four internal nodes, including the first k>2 cut case.
        for q in range(2, min(n+1, 4)+1):
            feature_set = set()
            for tree in trees(tuple(range(2*n)), q):
                paths, nodes = leaf_paths(tree)
                assert len(nodes) == q
                assert set(paths) == set(range(2*n))
                assert len(set(paths.values())) == 2*n
                features = tuple(int(displayed(paths, 2*u, 2*u+1, 2*v)) +
                                 int(displayed(paths, 2*v, 2*v+1, 2*u)) for u, v in edge_list)
                pair_nodes = [lca_path(paths[2*v], paths[2*v+1]) for v in range(n)]
                if q == 2:
                    colors = [p != () for p in pair_nodes]
                    assert all(s <= int(colors[u] != colors[v])
                               for s, (u, v) in zip(features, edge_list))
                else:
                    a, b = [p for p in nodes if p][:2]
                    ca = [a if not p else p for p in pair_nodes]
                    cb = [b if not p else p for p in pair_nodes]
                    assert all(s <= int(ca[u] != ca[v]) + int(cb[u] != cb[v])
                               for s, (u, v) in zip(features, edge_list))
                feature_set.add(features)
                counts['literal_trees'] += 1
                counts['pair_extraction_checks'] += len(edge_list)
            for bits in product((0, 1), repeat=len(edge_list)):
                edges = tuple(e for e, used in zip(edge_list, bits) if used)
                brute = max(sum(s*b for s, b in zip(f, bits)) for f in feature_set)
                expected = cuts(edges, n, 2) if q == 2 else 2 * cuts(edges, n, q-1)
                assert brute == expected, (n, q, edges, brute, expected)
                triples = input_triplets(edges)
                assert len(triples) == len(set(triples)) == 2*len(edges)
                witness = tuple((2*v, 2*v+1) for v in range(n))
                witness_paths, _ = leaf_paths(witness)
                assert all(displayed(witness_paths, *t) for t in triples)
                occurrences = Counter(x for t in triples for x in t)
                for v in range(n):
                    d = sum(v in e for e in edges)
                    assert occurrences[2*v] == 2*d and occurrences[2*v+1] == d
                counts['graph_optimum_checks'] += 1
            counts[f'n{n}_q{q}_score_patterns'] = len(feature_set)
    # The first nontrivial example: K3 has all six triplets mutually compatible.
    triangle = ((0, 1), (0, 2), (1, 2))
    assert [cuts(triangle, 3, 2), 2*cuts(triangle, 3, 2), 2*cuts(triangle, 3, 3)] == [2, 4, 6]
    return dict(sorted(counts.items()))


if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('--max-vertices', type=int, default=4, choices=(2, 3, 4))
    ap.add_argument('--report', type=Path)
    args = ap.parse_args()
    result = {'status': 'passed', 'method': 'literal rooted-tree enumeration',
              'counts': run(args.max_vertices)}
    text = json.dumps(result, indent=2) + '\n'
    print(text, end='')
    if args.report:
        args.report.write_text(text)
