"""Check the local charge identity, exact candidate count, and optimized witnesses."""

from itertools import combinations, product
from math import comb, prod
from pathlib import Path
from random import Random
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from fast_charges import (ABSENT, ChargeIndex, ClassTree, expanded_terms, optimize, read_input,
                          transition_bound, transitions)


def topology_table(n, rng):
    return {scope: (scope[0], rng.choice(scope[1:])) for scope in combinations(range(n), 4)}


def direct_charge(left, right, table):
    cost = 0
    for q, expected in table.items():
        a, b = left.intersection(q), right.intersection(q)
        if len(a) == 2 and len(b) in (1, 2):
            pair = a
        elif len(b) == 2 and len(a) == 1:
            pair = b
        else:
            continue
        cost += (min(tuple(sorted(pair)), tuple(sorted(set(q) - pair))) != expected)
    return cost


def restriction_lists(n, sizes):
    base = 1
    for count in sizes:
        group = list(range(base, base + count))
        base += count
        root = group[0]
        for leaf in group[1:]:
            root = root, leaf
        yield root
    assert base == n


def direct_choices(classes, split):
    left, right = set(), set()
    for tree, (a, b) in zip(classes, split):
        if a != ABSENT:
            left.update(x for x in tree.leaf_node if tree.contains(a, x))
        if b != ABSENT:
            right.update(x for x in tree.leaf_node if tree.contains(b, x))
    return left, right


def local_polynomial():
    all_terms = list(expanded_terms((0, 1), (2, 3)))
    assert len(all_terms) == 18
    count = 0
    for colors in product(range(3), repeat=4):
        left, right = [{i for i, side in enumerate(colors) if side == k} for k in (0, 1)]
        shape = sorted((tuple(sorted(left)), tuple(sorted(right))))
        if len(left) == 2 and len(right) in (1, 2):
            pair = left
        elif len(right) == 2 and len(left) == 1:
            pair = right
        else:
            pair = ()
        expected = int(tuple(sorted(pair)) in ((0, 1), (2, 3)))
        value = sum(w for l, r, w in all_terms if set(l) <= left and set(r) <= right)
        assert value == expected, (shape, value, expected)
        count += 1
    return count


def full_local_comparison(rng):
    tested = 0
    for n, sizes in ((5, (4,)), (6, (2, 3)), (7, (3, 1, 2)), (8, (2, 2, 3)), (9, (2, 2, 2, 2))):
        forest = tuple(restriction_lists(n, sizes))
        classes = tuple(ClassTree(t) for t in forest)
        table = topology_table(n, rng)
        index = ChargeIndex(iter(classes), table)
        assert index.term_updates <= 36 * len(table)
        found = 0
        for state in product(*(range(ABSENT, len(tree.children)) for tree in classes)):
            for split in transitions(classes, state):
                left, right = direct_choices(classes, split)
                assert index.charge(split) == direct_charge(left, right, table)
                found += 1
        assert found == transition_bound(classes)
        tested += found
    return tested


def all_rooted(taxa):
    if len(taxa) == 1:
        yield next(iter(taxa))
        return
    first = min(taxa)
    rest = sorted(taxa - {first})
    for count in range(len(rest)):
        for others in combinations(rest, count):
            left = {first, *others}
            for a in all_rooted(left):
                for b in all_rooted(taxa - left):
                    yield a, b


def leaf_set(tree):
    if isinstance(tree, int):
        return {tree}
    return leaf_set(tree[0]) | leaf_set(tree[1])


def profile(tree, chosen):
    if isinstance(tree, int):
        return tree if tree in chosen else None
    a, b = (profile(child, chosen) for child in tree)
    if a is None:
        return b
    if b is None:
        return a
    return (a, b) if min(leaf_set(a)) < min(leaf_set(b)) else (b, a)


def clades(tree):
    yield leaf_set(tree)
    if not isinstance(tree, int):
        for child in tree:
            yield from clades(child)


def independent_score(tree, table):
    clusters = tuple(clades((0, tree)))
    cost = 0
    for scope, indicated in table.items():
        q = set(scope)
        candidates = {min(tuple(sorted(side)), tuple(sorted(q - side))) for cluster in clusters
                      if len(side := cluster & q) == 2}
        assert len(candidates) == 1
        cost += next(iter(candidates)) != indicated
    return cost


def check_optima(rng):
    number = 0
    for n, sizes in ((4, (1, 2)), (5, (2, 2)), (6, (2, 3)), (7, (3, 2, 1)), (8, (4, 1, 2))):
        forest = tuple(restriction_lists(n, sizes))
        constraints = [(leaf_set(t), profile(t, leaf_set(t))) for t in forest]
        feasible = [t for t in all_rooted(set(range(1, n)))
                    if all(profile(t, allowed) == given for allowed, given in constraints)]
        assert feasible
        for trial in range(7):
            table = topology_table(n, rng)
            score, witness, stats = optimize(forest, table)
            truth = min(independent_score(t, table) for t in feasible)
            assert score == independent_score(witness, table) == truth
            assert all(profile(witness, allowed) == given for allowed, given in constraints)
            assert stats["evaluated_transitions"] < prod(8 * n_i for n_i in sizes)
            number += 1
    return number


def example():
    labels, forest, table = read_input(json.loads((ROOT / "examples/merge.json").read_text()))
    score, witness, stats = optimize(forest, table)
    assert independent_score(witness, table) == score
    return stats | {"computed_score": score, "taxa": len(labels),
                    "direct_quartet_inspections": stats["quartets"] * stats["evaluated_transitions"]}


if __name__ == "__main__":
    rng = Random(2306)
    print(json.dumps({"pointwise_charge_identities": local_polynomial(),
                      "scored_transitions": full_local_comparison(rng),
                      "brute_force_optima": check_optima(rng),
                      "example": example()}, indent=2, sort_keys=True))
