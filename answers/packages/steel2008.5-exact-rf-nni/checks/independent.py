"""Exact split-space oracle with independently generated rooted hierarchies."""

from fractions import Fraction
from functools import cache
from itertools import combinations
import json
from math import prod
from random import Random

from verify import enumerate_trees
from rf_search import climb, nni_gains, nni_normalizers, restrict


@cache
def hierarchies(nodes):
    if len(nodes) == 1:
        return (frozenset(),)
    head, *tail = nodes
    cluster = frozenset(nodes)
    result = []
    for size in range(len(tail)):
        for extra in combinations(tail, size):
            left = (head, *extra)
            right = tuple(node for node in tail if node not in extra)
            for a in hierarchies(left):
                for b in hierarchies(right):
                    result.append(a | b | {cluster})
    return tuple(result)


@cache
def split_library(leaves):
    rooted = leaves[1:]
    full = frozenset(rooted)
    return tuple(family - {full} for family in hierarchies(rooted))


def edge_splits(tree, labels):
    splits = set()
    pivot = min(labels)
    for u, neighbors in tree.items():
        for v in neighbors:
            if u >= v:
                continue
            seen = {v}
            todo = [u]
            while todo:
                cursor = todo.pop()
                seen.add(cursor)
                todo.extend(tree[cursor] - seen)
            a = (seen - {v}) & labels
            b = labels - a
            if len(a) > 1 and len(b) > 1:
                splits.add(frozenset(b if pivot in a else a))
    return frozenset(splits)


@cache
def normalizer(leaves, candidate, q):
    return sum(q ** (len(candidate ^ other) // 2) for other in split_library(leaves))


def score(tree, inputs):
    factors = []
    for observed, q in inputs:
        labels = {v for v in observed if v >= 0}
        fitted = edge_splits(tree, labels)
        actual = edge_splits(observed, labels)
        z = normalizer(tuple(sorted(labels)), fitted, q)
        factors.append(q ** (len(fitted ^ actual) // 2) / z)
    return prod(factors)


def alternatives(tree):
    for u in tree:
        for v in tree[u]:
            if not u < v < 0:
                continue
            b = max(tree[u] - {v})
            for c in tree[v] - {u}:
                neighbor = {s: adj.copy() for s, adj in tree.items()}
                for a, d in ((u, b), (v, c)):
                    neighbor[a].remove(d)
                    neighbor[d].remove(a)
                for a, d in ((u, c), (v, b)):
                    neighbor[a].add(d)
                    neighbor[d].add(a)
                yield (u, v, b, c), neighbor


def relabel(tree):
    change = {v: 17 * v + 3 if v >= 0 else -5 - 17 * abs(v) for v in tree}
    return {change[v]: {change[u] for u in adj} for v, adj in tree.items()}


def check_reversal():
    q = Fraction(1, 2)
    caterpillar = {
        -4: {-2, 0, 5}, -3: {-1, 1, 4}, -2: {-4, -1, 3}, -1: {-3, -2, 2},
        0: {-4}, 1: {-3}, 2: {-1}, 3: {-2}, 4: {-3}, 5: {-4},
    }
    star = dict(alternatives(caterpillar))[-2, -1, 3, -3]
    labels = set(range(6))
    old_splits = edge_splits(caterpillar, labels)
    new_splits = edge_splits(star, labels)
    assert len(old_splits ^ new_splits) == 2
    assert normalizer(tuple(sorted(labels)), old_splits, q) == Fraction(77, 4)
    assert normalizer(tuple(sorted(labels)), new_splits, q) == 20
    inputs = [(caterpillar, q)] * 9 + [(star, q)] * 10
    ratio = score(star, inputs) / score(caterpillar, inputs)
    assert ratio == 2 * Fraction(77, 80)**19 < 1
    return str(ratio)


def main():
    rng = Random(1736)
    source = [relabel(t) for t in enumerate_trees(7)[::73]]
    labels = {v for v in source[0] if v >= 0}
    paths = (Fraction(1, 9973), Fraction(17, 19), Fraction(1))
    tested = 0
    ascents = 0
    for tree in source:
        parts = [set(rng.sample(sorted(labels), n)) for n in (3, 4, 5, 6, 7)]
        inputs = [(restrict(rng.choice(source), small)[0], q)
                  for small, q in zip(parts, (*paths, *paths[:2]), strict=True)]
        ratio = nni_gains(tree, inputs)
        base = score(tree, inputs)
        for move, neighbor in alternatives(tree):
            assert ratio[move] == score(neighbor, inputs) / base
            tested += 1
        local = climb(tree, inputs)
        optimum = score(local, inputs)
        assert optimum >= base
        assert all(score(neighbor, inputs) <= optimum for _, neighbor in alternatives(local))
        ascents += optimum > base

    uniform = [(source[-1], Fraction(1))]
    assert set(nni_gains(source[0], uniform).values()) == {1}
    assert climb(source[0], uniform) == source[0]
    triple = set(sorted(labels)[:3])
    leaf_only, _ = restrict(source[0], triple)
    assert nni_normalizers(leaf_only, Fraction(1, 9973)) == (1, {})
    trio = [(leaf_only, Fraction(1, 9973))]
    assert set(nni_gains(source[0], trio).values()) == {1}
    assert score(source[0], trio) == 1
    print(json.dumps({
        "sparse_label_mixed_subset_ratios": tested,
        "strict_local_search_improvements": ascents,
        "uniform_and_three_leaf_ties": True,
        "equal_weight_reversal_ratio": check_reversal(),
    }, indent=2))


if __name__ == "__main__":
    main()
