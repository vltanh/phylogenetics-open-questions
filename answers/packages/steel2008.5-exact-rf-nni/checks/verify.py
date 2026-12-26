"""Exact comparisons against enumerated small labeled tree spaces."""

from fractions import Fraction as F
from itertools import combinations, product
from math import prod
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "code"))
from rf_search import (apply_nni, climb, internal_splits, moment_weights,
                       nni_gains, nni_normalizers, restrict)


def enumerate_trees(n):
    rows = [{-1: {0, 1, 2}, 0: {-1}, 1: {-1}, 2: {-1}}]
    for leaf in range(3, n):
        fresh = 1 - leaf
        extended = []
        for tree in rows:
            for u, adjacent in tree.items():
                for v in adjacent:
                    if u >= v:
                        continue
                    new = {k: set(value) for k, value in tree.items()}
                    new[u].remove(v)
                    new[u].add(fresh)
                    new[v].remove(u)
                    new[v].add(fresh)
                    new[fresh] = {u, v, leaf}
                    new[leaf] = {fresh}
                    extended.append(new)
        rows = extended
    return rows


LIBRARY = {}


def brute_likelihood(hypothesis, observed, q):
    labels = sorted(v for v in observed if v >= 0)
    kept = set(labels)
    n = len(kept)
    if n == 3:
        return F(1)
    if n not in LIBRARY:
        masks = {i: 1 << i for i in range(n)}
        LIBRARY[n] = [internal_splits(tree, masks) for tree in enumerate_trees(n)]
    masks = {v: 1 << i for i, v in enumerate(labels)}
    expected = internal_splits(restrict(hypothesis, kept)[0], masks)
    actual = internal_splits(observed, masks)
    distance_half = len(expected - actual)
    partition = sum(q ** len(expected - other) for other in LIBRARY[n])
    return q ** distance_half / partition


def verify_moments():
    for degree in range(22):
        weights = moment_weights(degree)
        moment = 1
        for power in range(degree + 1):
            assert sum(value * j**power for j, value in enumerate(weights)) == moment
            moment *= 2 * power + 1
    print("253 exact arithmetic closure moments match the double factorial")


def verify_neighborhood():
    count = 0
    for n in (4, 5, 6):
        trees = enumerate_trees(n)
        for tree, q in product(trees, (F(1, 5), F(2, 3), F(1))):
            current, alternative = nni_normalizers(tree, q)
            assert current * brute_likelihood(tree, tree, q) == 1
            for move, partition in alternative.items():
                other = apply_nni(tree, move)
                assert partition * brute_likelihood(other, other, q) == 1
                count += 1
    print(f"{count} exact NNI normalizers match the full labeled-tree sum")


def verify_super():
    supers = enumerate_trees(6)[::7]
    count = 0
    for t in supers:
        inputs = []
        for i, labels in enumerate(combinations(range(6), 4)):
            gene = restrict(supers[i % len(supers)], set(labels))[0]
            inputs.append((gene, F(i + 2, i + 4)))
        for labels in combinations(range(6), 5):
            inputs.append((restrict(supers[1], set(labels))[0], F(13, 20)))
        inputs.append((supers[-3], F(2, 5)))
        current_likelihood = prod(brute_likelihood(t, g, q) for g, q in inputs)
        for move, ratio in nni_gains(t, inputs).items():
            nxt = apply_nni(t, move)
            assert ratio * current_likelihood == prod(brute_likelihood(nxt, g, q) for g, q in inputs)
            count += 1
        local = climb(t, inputs)
        assert all(r <= 1 for r in nni_gains(local, inputs).values())
    print(f"{count} mixed-taxon supertree NNI ratios match exhaustive probabilities")


def rooted_cluster_check():
    def as_rooted(tree, node, incoming):
        if node >= 0:
            return node
        return tuple(as_rooted(tree, child, node) for child in tree[node] if child != incoming)

    def rooted_restrict(tree, keep):
        if isinstance(tree, int):
            return tree if tree in keep else None
        retained = tuple(item for child in tree
                         if (item := rooted_restrict(child, keep)) is not None)
        if len(retained) == 1:
            return retained[0]
        return retained if retained else None

    def clusters(tree):
        if isinstance(tree, int):
            return frozenset([tree]), set()
        left, left_clusters = clusters(tree[0])
        right, right_clusters = clusters(tree[1])
        return left | right, left_clusters | right_clusters | {left | right}

    checked = 0
    for tree in enumerate_trees(6)[::3]:
        outgroup = 0
        root = next(iter(tree[outgroup]))
        rooted = as_rooted(tree, root, outgroup)
        for subset in combinations(range(1, 6), 4):
            keep = set(subset)
            restricted, _ = restrict(tree, keep | {outgroup})
            restricted_root = next(iter(restricted[outgroup]))
            leaf_set, direct = clusters(rooted_restrict(rooted, keep))
            _, with_outgroup = clusters(as_rooted(restricted, restricted_root, outgroup))
            assert direct - {leaf_set} == with_outgroup - {leaf_set}
            checked += 1
    print(f"{checked} rooted restrictions commute with common outgroup augmentation")


def strict_reversal():
    caterpillar = {
        -4: {-2, 0, 5}, -3: {-1, 1, 4}, -2: {-4, -1, 3}, -1: {-3, -2, 2},
        0: {-4}, 1: {-3}, 2: {-1}, 3: {-2}, 4: {-3}, 5: {-4},
    }
    move = (-2, -1, 3, -3)
    three_cherries = apply_nni(caterpillar, move)
    q = F(1, 2)
    old, alternatives = nni_normalizers(caterpillar, q)
    assert old == F(77, 4) and alternatives[move] == 20
    inputs = [(caterpillar, q)] * 9 + [(three_cherries, q)] * 10
    exact = nni_gains(caterpillar, inputs)[move]
    assert exact == 2 * F(77, 80)**19 < 1
    print("Equal-weight strict reversal matches normalized ratio 2*(77/80)^19 < 1")


if __name__ == "__main__":
    verify_moments()
    verify_neighborhood()
    verify_super()
    rooted_cluster_check()
    strict_reversal()
