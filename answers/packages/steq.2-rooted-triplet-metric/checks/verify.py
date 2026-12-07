#!/usr/bin/env python3
"""Exact population tests, independent counts, and a seeded abstract MSC replay."""

from fractions import Fraction
from itertools import combinations
from math import exp, inf, lcm
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from triplet_metric import anchor_counts, estimate_distances, opposite_anchor, pair, read_distances, upgma


def leaf_paths(tree, prefix=()):
    if isinstance(tree, str):
        return {tree: prefix}
    return {x: p for i, child in enumerate(tree)
            for x, p in leaf_paths(child, prefix + (i,)).items()}


def common(p, q):
    i = 0
    while i < min(len(p), len(q)) and p[i] == q[i]:
        i += 1
    return p[:i]


def triplet(tree_paths, triple):
    depths = [(len(common(tree_paths[x], tree_paths[y])), (x, y))
              for x, y in combinations(sorted(triple), 2)]
    highest, result = max(depths)
    return result if sum(h == highest for h, _ in depths) == 1 else None


def split_clades(tree):
    if isinstance(tree, str):
        return frozenset({tree}), set()
    roots = [split_clades(child) for child in tree]
    clade = frozenset().union(*(r for r, _ in roots))
    return clade, {clade}.union(*(cs for _, cs in roots))


def probabilities(species, retention):
    paths = leaf_paths(species)
    labels = sorted(paths)
    distance = {}

    def recurse(tree, position, value):
        if position:
            value *= retention.get(frozenset(leaf_paths(tree)), Fraction(1))
        distance[position] = value
        if not isinstance(tree, str):
            for i, child in enumerate(tree):
                recurse(child, position + (i,), value)

    recurse(species, (), Fraction(1))
    frequencies = {}
    for triple_set in combinations(labels, 3):
        sister = triplet(paths, triple_set)
        a, b = sister
        c = next(x for x in triple_set if x not in sister)
        lo = common(paths[a], paths[b])
        hi = common(lo, paths[c])
        fail = distance[lo] / distance[hi]
        frequencies[triple_set] = {p: fail / 3 if p != sister else 1 - 2 * fail / 3
                                   for p in combinations(triple_set, 2)}
    expected = {(x, y): distance[common(paths[x], paths[y])] for x, y in combinations(labels, 2)}
    return labels, frequencies, expected


def population_table(anchor, labels, frequencies):
    table = {}
    for x, y in combinations((x for x in labels if x != anchor), 2):
        triple = frequencies[tuple(sorted((anchor, x, y)))]
        p = [triple[pair(anchor, x)], triple[pair(anchor, y)], triple[x, y]]
        n = lcm(*(value.denominator for value in p))
        table[x, y] = [int(n * value) for value in p] + [n]
    return table


def verify_population(species, retention):
    labels, frequencies, expected = probabilities(species, retention)
    a = labels[0]
    first = population_table(a, labels, frequencies)
    b = opposite_anchor(labels, first)
    assert expected[pair(a, b)] == 1
    second = population_table(b, labels, frequencies)
    obtained = read_distances(labels, first, second, a, b)
    assert obtained == expected
    for (x, y), d in obtained.items():
        max_any = max([Fraction(1, 3)] + [
            frequencies[tuple(sorted((x, y, z)))][x, y]
            for z in labels if z != x and z != y
        ])
        assert d == Fraction(3, 2) * (1 - max_any)
    recovered, _ = upgma(labels, obtained)
    assert split_clades(recovered) == split_clades(species)
    return labels, frequencies


def average_separation(labels, frequencies):
    return {(x, y): len(labels) - 1 - sum(
        frequencies[tuple(sorted((x, y, z)))][x, y] for z in labels if z != x and z != y
    ) for x, y in combinations(labels, 2)}


def verify_average_counterexamples():
    quartet = ((("a", "b"), "c"), "d")
    retention = {frozenset("ab"): Fraction(1, 4), frozenset("abc"): Fraction(7, 8)}
    labels, data = verify_population(quartet, retention)
    result, _ = upgma(labels, average_separation(labels, data))
    assert split_clades(result) == split_clades((("a", "b"), ("c", "d")))

    quintet = (quartet, "e")
    retention = {frozenset("ab"): Fraction(1, 16), frozenset("abc"): Fraction(15, 16),
                 frozenset("abcd"): Fraction(1, 16)}
    labels, data = verify_population(quintet, retention)
    d = average_separation(labels, data)
    true_pair = d["a", "c"] + d["d", "e"]
    one_other = d["a", "d"] + d["c", "e"]
    wrong_pair = d["a", "e"] + d["c", "d"]
    assert wrong_pair < min(true_pair, one_other)
    print(f"PASS: wrong four-point split at finite parameters; sums {true_pair}, {one_other}, {wrong_pair}")


def verify_profiles():
    genes = [((("a", "d"), "b"), ("c", "e")),
             ("d", ("b", "c"), "a"),
             ((("a", "b"), "c"), "e"),
             (("a", "b"), ("c", "d"), "e")]
    for anchor in "abcde":
        expected = {}
        for tree in genes:
            paths = leaf_paths(tree)
            if anchor not in paths:
                continue
            for x, y in combinations(sorted(paths.keys() - {anchor}), 2):
                result = triplet(paths, (anchor, x, y))
                row = expected.setdefault((x, y), [0, 0, 0, 0])
                row[3] += 1
                if result is not None:
                    index = [pair(anchor, x), pair(anchor, y), (x, y)].index(result)
                    row[index] += 1
        assert anchor_counts(lambda: iter(genes), anchor, True) == expected
    print("PASS: exact anchored profile counts with missing taxa and arbitrary multifurcations")


def verify_taxon_validation():
    for labels, tree in [("aabc", (("a", "b"), "c")),
                         ("abc", (("a", "b"), "b")),
                         ("abc", (("a", "b"), "d"))]:
        try:
            estimate_distances(labels, lambda: iter((tree,)))
        except ValueError:
            pass
        else:
            raise AssertionError(f"accepted malformed taxon data: {labels}, {tree}")
    print("PASS: duplicate and undeclared taxa are rejected")


def coalesce(species, edge_length, rng, root=True):
    if isinstance(species, str):
        return [species]
    pool = [tree for child in species for tree in coalesce(child, edge_length, rng, root=False)]
    remaining = inf if root else edge_length
    while len(pool) > 1:
        wait = rng.expovariate(len(pool) * (len(pool) - 1) / 2)
        if wait > remaining:
            break
        remaining -= wait
        a, b = sorted(rng.sample(range(len(pool)), 2))
        left, right = pool[a], pool[b]
        del pool[b], pool[a]
        pool.append((left, right))
    return pool


def prune(tree, rng):
    if isinstance(tree, str):
        return tree if rng.random() < 0.87 else None
    kept = tuple(child for x in tree if (child := prune(x, rng)) is not None)
    if len(kept) > 1:
        return kept
    return kept[0] if kept else None


def verify_loci():
    species = ((("a", "b"), "c"), (("d", "e"), "f"))
    rng = Random(279173)
    loci = [tree for _ in range(6000)
            if (tree := prune(coalesce(species, 1.0, rng)[0], rng)) is not None]
    anchors, estimated = estimate_distances("abcdef", lambda: iter(loci))
    expected = probabilities(species, {frozenset(s): exp(-1) for s in ("ab", "abc", "de", "def")})[2]
    assert estimated[pair(*anchors)] == expected[pair(*anchors)] == 1
    recovered, _ = upgma("abcdef", estimated)
    assert split_clades(recovered) == split_clades(species)
    error = max(abs(estimated[p] - d) for p, d in expected.items())
    assert error < 0.04
    print(f"PASS: seeded MSC with independent deletion recovers the rooted tree; max error {error:.4f}")


if __name__ == "__main__":
    verify_average_counterexamples()
    verify_profiles()
    verify_taxon_validation()
    verify_loci()
