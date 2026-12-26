#!/usr/bin/env python3
"""Exact finite checks of simultaneous MDC and feasible reference-split retention."""

from collections import defaultdict
from fractions import Fraction
from functools import cache
from itertools import combinations, product
from random import Random


def node(left, right):
    return tuple(sorted((left, right), key=lambda tree: min(leaves(tree))))


@cache
def leaves(tree):
    if isinstance(tree, int):
        return frozenset((tree,))
    left, right = tree
    return leaves(left) | leaves(right)


@cache
def clades(tree):
    if isinstance(tree, int):
        return frozenset((leaves(tree),))
    left, right = tree
    return clades(left) | clades(right) | {leaves(tree)}


@cache
def binaries(labels):
    if len(labels) == 1:
        return labels
    result = []
    for size in range(1, len(labels)):
        for tail in combinations(labels[1:], size - 1):
            left = (labels[0], *tail)
            right = tuple(x for x in labels if x not in left)
            result.extend(node(l, r) for l, r in product(binaries(left), binaries(right)))
    return tuple(result)


def restrict(tree, labels):
    if isinstance(tree, int):
        return tree if tree in labels else None
    left, right = (restrict(child, labels) for child in tree)
    if left is None:
        return right
    if right is None:
        return left
    return node(left, right)


def maximal_clades(tree, support):
    eligible = [clade for clade in clades(tree) if clade <= support]
    return {clade for clade in eligible if all(not clade < larger for larger in eligible)}


def optimize(reference, observed):
    retained = leaves(observed)
    attachments = defaultdict(list)

    def visit(tree):
        if isinstance(tree, int):
            return
        for part in tree:
            if leaves(part) & retained:
                visit(part)
        for part in tree:
            if leaves(part) & retained:
                continue
            inside = leaves(tree) & retained
            target = next(clade for clade in maximal_clades(observed, inside) if min(inside) in clade)
            attachments[target].append(part)

    def graft(tree):
        result = tree
        if not isinstance(tree, int):
            result = node(*(graft(child) for child in tree))
        for part in attachments[leaves(tree)]:
            result = node(result, part)
        return result

    visit(reference)
    return graft(observed)


def population_counts(reference, gene):
    return {c: len(maximal_clades(gene, c)) for c in clades(reference)}


def check_one(reference, observed, completions):
    target = optimize(reference, observed)
    retained = leaves(observed)
    assert restrict(target, retained) == observed
    assert leaves(target) == leaves(reference)
    expected = {c: max(1, len(maximal_clades(observed, c & retained))) for c in clades(reference)}
    actual = population_counts(reference, target)
    assert actual == expected
    for order in [sorted(leaves(reference)-retained), sorted(leaves(reference)-retained, reverse=True)]:
        current = observed
        for x in order:
            live = leaves(current)
            b = min((c for c in clades(reference) if x in c and c & live), key=len)
            a = min(maximal_clades(current, b & live), key=lambda t: tuple(sorted(t)))
            def add(t):
                if leaves(t) == a:
                    return node(t, x)
                return t if isinstance(t, int) else node(add(t[0]), add(t[1]))
            current = add(current)
        assert restrict(current, retained) == observed
        assert population_counts(reference, current) == expected
    for alternative in completions:
        assert all(c >= expected[a] for a, c in population_counts(reference, alternative).items())
    return len(completions)


def test_rooted():
    checked = compared = 0
    for n in range(3, 6):
        taxa = tuple(range(n))
        full = binaries(taxa)
        for size in range(1, n + 1):
            for retained in map(frozenset, combinations(taxa, size)):
                possibilities = defaultdict(list)
                for completion in full:
                    possibilities[restrict(completion, retained)].append(completion)
                for reference in full:
                    for observed, completions in possibilities.items():
                        compared += check_one(reference, observed, completions)
                        checked += 1
    rng = Random(5686)
    taxa = tuple(range(7))
    for _ in range(120):
        reference = rng.choice(binaries(taxa))
        retained = frozenset(rng.sample(taxa, rng.randrange(1, len(taxa) + 1)))
        observed = rng.choice(binaries(tuple(sorted(retained))))
        others = [gene for gene in rng.sample(binaries(taxa), 150)
                  if restrict(gene, retained) == observed]
        compared += check_one(reference, observed, others)
        checked += 1
    return checked, compared


def nontrivial_splits(ingroup):
    return {c for c in clades(ingroup) if 1 < len(c) < len(leaves(ingroup))}


def test_unrooted():
    # Root at observed anchor 0, which is outside all represented sides.
    total = 0
    for n in range(4, 7):
        ingroup = tuple(range(1, n))
        candidates = binaries(ingroup)
        for size in range(2, n):
            for retained in map(frozenset, combinations(ingroup, size)):
                groups = defaultdict(list)
                for c in candidates:
                    groups[restrict(c, retained)].append(c)
                for reference in candidates:
                    ref_splits = nontrivial_splits(reference)
                    for observed, alternatives in groups.items():
                        permitted = {a for a in ref_splits
                                     if len(a & retained) <= 1 or a & retained in clades(observed)}
                        optimal = nontrivial_splits(optimize(reference, observed))
                        assert ref_splits & optimal == permitted
                        assert all(nontrivial_splits(t) & ref_splits <= permitted for t in alternatives)
                        total += 1
    return total


def test_rf_mdc_gap():
    # Bansal's RF optimizer grafts x=3 above the LCA of A={0,1}, the gene root.
    reference, observed = node(node(node(0, 1), 3), 2), node(node(0, 2), 1)
    rf = node(observed, 3)
    best = optimize(reference, observed)
    assert len(clades(reference) & clades(rf)) == len(clades(reference) & clades(best))
    affected = frozenset((0, 1, 3))
    assert population_counts(reference, rf)[affected] == 3
    assert population_counts(reference, best)[affected] == 2


def test_normalized_lengths():
    # The grid contains the optimum for a support of size three.
    tested = 0
    for reference in product(range(1, 4), repeat=4):
        total = sum(reference)
        for retained_size in range(4):
            for shared in combinations(range(4), retained_size):
                baseline = tuple(reference[i] for i in shared) + (0,) * (3 - len(shared))
                omitted = tuple(w for i, w in enumerate(reference) if i not in shared)
                gap = sum(omitted)
                predicted_square = sum(w * w for w in omitted) + Fraction(gap ** 2, 3)
                allocation = tuple(w + Fraction(gap, 3) for w in baseline)
                value = lambda x: sum(w * w for w in omitted) + sum(
                    (a - w) ** 2 for a, w in zip(x, baseline))
                assert sum(allocation) == total
                assert min(allocation) > 0
                assert value(allocation) == predicted_square
                # The grid in units of 1/3 contains the exact optimum.
                for left in range(3 * total + 1):
                    for middle in range(3 * total - left + 1):
                        right = 3 * total - left - middle
                        x = tuple(Fraction(w, 3) for w in (left, middle, right))
                        assert value(x) >= predicted_square
                        assert gap + sum(abs(a - w) for a, w in zip(x, baseline)) >= 2 * gap
                tested += 1
    return tested


if __name__ == "__main__":
    cases, comparisons = test_rooted()
    split_cases = test_unrooted()
    test_rf_mdc_gap()
    lengths = test_normalized_lengths()
    assert min(cases, comparisons, split_cases, lengths) > 0
    print("Graft, lineage, split retention and length checks passed.")
