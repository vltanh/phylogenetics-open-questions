"""Exact restriction distances and marked position histograms."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import chain, combinations, permutations, product
from math import comb, perm
from graphlib import TopologicalSorter
from pathlib import Path
import argparse
import json

from rf_moments import graph_clusters


def code(edges, leaves):
    """Canonical directed adjacency with the designated leaves in position order."""
    nodes = set(chain.from_iterable(edges)) | set(leaves)
    pred = {v: set() for v in nodes}
    for a, b in edges:
        pred[b].add(a)
    # An isomorphism preserves the descendant mask of every internal vertex.
    masks = {v: 1 << i for i, v in enumerate(leaves)}
    groups = defaultdict(list)
    for v in reversed(tuple(TopologicalSorter(pred).static_order())):
        if v not in masks:
            masks[v] = 0
            for a, b in edges:
                if a == v:
                    masks[v] |= masks[b]
            groups[masks[v]].append(v)

    def encode(order):
        idx = {v: i for i, v in enumerate(chain(leaves, *order))}
        return tuple(sorted((idx[a], idx[b]) for a, b in edges))

    return min(encode(p) for p in product(*(permutations(groups[k]) for k in sorted(groups))))


def restrictions(taxa, net, r=3):
    """Compute labelled restrictions using the lowest stable ancestor."""
    graph_clusters(taxa, net)
    leaf = {label: str(v) for v, label in net["leaves"].items()}
    edges = {(str(x), str(y)) for x, y in net["edges"]}
    parents = {v: set() for v in leaf.values()}
    for a, b in edges:
        parents.setdefault(a, set())
        parents.setdefault(b, set()).add(a)
    order = tuple(TopologicalSorter(parents).static_order())
    above, stable = {}, {}
    for v in order:
        ps = parents[v]
        above[v] = {v}.union(*(above[p] for p in ps))
        stable[v] = {v} | (set.intersection(*(stable[p] for p in ps)) if ps else set())
    result = {}
    for subset in combinations(taxa, r):
        sinks = tuple(leaf[x] for x in subset)
        common = set.intersection(*(stable[v] for v in sinks))
        root = max(common, key=lambda v: len(stable[v]))
        nodes = {v for v in set.union(*(above[x] for x in sinks)) if root in above[v]}
        arcs = {(x, y) for x, y in edges if x in nodes and y in nodes}
        while True:
            for v in nodes - {root} - set(sinks):
                ps = [a for a, b in arcs if b == v]
                cs = [b for a, b in arcs if a == v]
                if len(ps) == len(cs) == 1:
                    nodes.remove(v)
                    arcs.difference_update({(ps[0], v), (v, cs[0])})
                    arcs.add((ps[0], cs[0]))
                    break
            else:
                break
        for x in permutations(subset):
            result[x] = code(arcs, tuple(leaf[z] for z in x))
    return result


def masks(r, h):
    """All partial bijections, with strict extensions first."""
    for k in range(min(r, h), -1, -1):
        for a in combinations(range(r), k):
            for b in permutations(range(h), k):
                yield frozenset(zip(a, b))


def pair_counts(table, r, other, h):
    """Invert equalities on projected positions by descending cardinality."""
    totals = Counter()
    by_mask = {}
    for mask in masks(r, h):
        axes = sorted(mask)
        left, right = defaultdict(Counter), defaultdict(Counter)
        for row, tag in table.items():
            left[tuple(row[i] for i, _ in axes)][tag] += 1
        for row, tag in other.items():
            right[tuple(row[j] for _, j in axes)][tag] += 1
        exact = Counter()
        for x in left.keys() & right.keys():
            for a, u in left[x].items():
                for b, v in right[x].items():
                    exact[a, b] += u * v
        for q, c in by_mask.items():
            if mask < q:
                exact.subtract(c)
        assert all(v >= 0 for v in exact.values())
        by_mask[mask] = +exact
        for (a, b), count in by_mask[mask].items():
            totals[a, b, mask] = count
    assert sum(totals.values()) == len(table)*len(other)
    return totals


def ranks(r):
    return (2, 3) if r == "both" else (r,)


def summarize(tables):
    single = Counter()
    pairs = Counter()
    for r, a in tables.items():
        single.update(a.values())
        for h, b in tables.items():
            pairs.update(pair_counts(a, r, b, h))
    return single, pairs


def profile(taxa, net, r):
    full, reps = {}, {}
    for k in ranks(r):
        full[k] = {u: (k, tag) for u, tag in restrictions(taxa, net, k).items()}
        reps[k] = {u: full[k][u] for u in combinations(taxa, k)}
    return (*summarize(reps), *summarize(full))


def moments(n, r, first, second):
    a, aa, _, _ = first
    _, _, b, bb = second
    m = sum((Fraction(x * b[tag], perm(n, tag[0])) for tag, x in a.items()), Fraction())
    q = sum((Fraction(x * bb[key], perm(n, key[0][0] + key[1][0] - len(key[2])))
             for key, x in aa.items() if bb[key]), Fraction())
    return 2 * (sum(comb(n, k) for k in ranks(r)) - m), 4 * (q - m*m)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    parser.add_argument("--arity", choices=("2", "3", "both"), default="3")
    args = parser.parse_args()
    data = json.loads(args.input.read_text())
    taxa = data["taxa"]
    r = "both" if args.arity == "both" else int(args.arity)
    profiles = [profile(taxa, net, r) for net in data["networks"]]
    for i, j in combinations(range(len(profiles)), 2):
        m, v = moments(len(taxa), r, profiles[i], profiles[j])
        print(json.dumps(dict(i=i, j=j, mean=str(m), variance=str(v))))


if __name__ == "__main__":
    main()
