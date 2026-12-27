"""Reproduce small-tier counts and test the exact marked-gadget identities."""

from fractions import Fraction
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb, factorial
from pathlib import Path
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from census import (ROOT as ROOT_KIND, RETICULATION, TREE, adjacency, attach_gadget,
                    canonical, census, layer_networks, permutation_network)


TOTALS = ((1, 0, 1, 9, 109), (1, 2, 18, 225, 3881), (3, 21, 279, 4980, 113424))
PUBLISHED_WEIGHTS = {(1, 2): "1", (1, 3): "33/4", (2, 2): "35/2", (2, 3): "879/4",
                     (3, 2): "276", (3, 3): "19701/4"}


def direct_group(kinds, arcs):
    edges = set(arcs)
    trees = [i for i, kind in enumerate(kinds) if kind == TREE]
    retics = [i for i, kind in enumerate(kinds) if kind == RETICULATION]
    count = 0
    for t, h in product(permutations(trees), permutations(retics)):
        f = list(range(len(kinds)))
        for i, j in zip(trees + retics, t + h, strict=True):
            f[i] = j
        count += all((f[u], f[v]) in edges for u, v in arcs)
    return count


def direct_shape(kinds, arcs, n, r):
    assert len(arcs) == 2 * n + 3 * r - 1 == len(set(arcs))
    assert len(kinds) == 2 * (n + r)
    parents, children = adjacency(kinds, arcs)
    for i, kind in enumerate(kinds):
        expected = {ROOT_KIND: (0, 1), TREE: (1, 2), RETICULATION: (2, 1)}.get(kind, (1, 0))
        assert (len(parents[i]), len(children[i])) == expected
    seen = set()
    pending = set(range(len(kinds)))
    while ready := {v for v in pending if set(parents[v]) <= seen}:
        seen.update(ready)
        pending.difference_update(ready)
    assert not pending


def family_checks():
    tried = 0
    for n, r in ((1, 5), (1, 6), (2, 4), (3, 4), (6, 4)):
        count = r if n >= 2 else r - 2
        keys = set()
        for perm in permutations(range(count)):
            kinds, arcs = permutation_network(n, r, perm)
            direct_shape(kinds, arcs, n, r)
            key, order = canonical(kinds, arcs)
            assert order == 1
            keys.add(key)
            tried += 1
        assert len(keys) == factorial(count)

    glued = {}
    for perm in permutations(range(2)):
        base = permutation_network(2, 2, perm)
        for marks in combinations_with_replacement(base[1], 2):
            state = base
            latest = {}
            for arc in marks:
                state = attach_gadget(*state, latest.get(arc, arc))
                latest[arc] = len(state[0]) - 1, arc[1]
            direct_shape(*state, 2, 8)
            key, order = canonical(*state)
            assert order == 16 and key not in glued
            glued[key] = marks
    return tried, len(glued)


def checked_census():
    results = []
    for n, maximum in ((1, 6), (2, 5), (3, 4)):
        weights = []
        for r in range(maximum + 1):
            result = census(n, r)
            weight = Fraction(result["reciprocal_weight"])
            marked = Fraction(result["contractible_gadget_weight"])
            if weight:
                counts = result["by_automorphism_order"]
                total = result["total"]
                rigid = counts.get(1, 0)
                uniform = Fraction(1, total)
                probability = 1 - rigid * uniform
                distance = sum(count * abs(1 / (order * weight) - uniform)
                               for order, count in counts.items()) / 2
                assert 2 * weight <= total + rigid
                if probability <= Fraction(1, 2):
                    assert distance == rigid * (1 / weight - uniform)
                    assert probability / 3 <= distance <= probability
                result["total_variation"] = str(distance)
            if r <= 4:
                assert result["total"] == TOTALS[n - 1][r]
            if (n, r) in PUBLISHED_WEIGHTS:
                assert weight == Fraction(PUBLISHED_WEIGHTS[n, r])
            if r > 0:
                preceding_edges = 2 * n + 3 * (r - 1) - 1
                assert comb(preceding_edges, 2) * weights[-1] <= 2 * r * weight
            if r >= 3:
                former_edges = 2 * n + 3 * (r - 3) - 1
                assert marked == former_edges * weights[-3] / 4
            else:
                assert marked == 0
            weights.append(weight)
            results.append(result)
    return results


if __name__ == "__main__":
    group_comparisons = 0
    for n, r in ((1, 2), (1, 3), (2, 2), (2, 3)):
        for kinds, arcs in layer_networks(n, r):
            assert canonical(kinds, arcs)[1] == direct_group(kinds, arcs)
            group_comparisons += 1
    permutations_checked, marked_pairs = family_checks()
    print(json.dumps({"tiers": checked_census(), "direct_group_comparisons": group_comparisons,
                      "permutation_networks": permutations_checked,
                      "distinct_two_gadget_networks": marked_pairs}, indent=2))
