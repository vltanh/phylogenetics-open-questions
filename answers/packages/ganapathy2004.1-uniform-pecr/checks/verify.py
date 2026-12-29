"""Exact enumeration of all accepted proposal paths for small input trees."""

from collections import defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from math import comb, prod
from pathlib import Path
import random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from uniform_pecr import Sampler, all_resolutions, edge, internal_splits


@lru_cache(maxsize=None)
def hierarchies(labels):
    """Independent enumeration by recursive clusters, anchored on leaf zero."""
    if len(labels) == 1:
        return (labels[0],)
    lead, *tail = labels
    trees = []
    for size in range(len(tail)):
        for group in combinations(tail, size):
            left = (lead, *group)
            right = tuple(x for x in tail if x not in group)
            trees.extend(product(hierarchies(left), hierarchies(right)))
    return tuple(trees)


def census(n):
    trees = []
    for h in hierarchies(tuple(range(1, n))):
        edges = []
        next_id = n + 1

        def add_subtree(subtree, parent):
            nonlocal next_id
            if isinstance(subtree, int):
                edges.append(edge(subtree, parent))
            else:
                node = next_id
                next_id += 1
                edges.append(edge(node, parent))
                for child in subtree:
                    add_subtree(child, node)

        add_subtree(h[0], n)
        add_subtree(h[1], n)
        edges.append(edge(0, n))
        trees.append(frozenset(edges))
    return trees


def exact_mass(tree, radii):
    sampler = Sampler(tree, radii)
    m = len(sampler.internal)
    law = defaultdict(Fraction)
    for row in sampler.rows:
        r = row.radius
        branch = Fraction(row.weight, sampler.total)
        if row.interacting:
            proposals = (
                (a, b, *extra)
                for a, b in sampler.adjacent_pairs
                for extra in combinations((i for i in range(m) if i not in (a, b)), r - 2)
            )
            branch /= len(sampler.adjacent_pairs) * comb(m - 2, r - 2)
        else:
            proposals = combinations(range(m), r)
            branch /= comb(m, r)
        for indices in proposals:
            parts = sampler.components(indices)
            if not row.interacting and len(parts) != r:
                continue
            local = [all_resolutions(len(c.ports)) for c in parts]
            retained = [[u for u in outcomes if not (internal_splits(u) & c.old_splits)]
                        for c, outcomes in zip(parts, local, strict=True)]
            if row.interacting:
                resolution_count = prod(map(len, local))
                marks = sum(a in indices and b in indices for a, b in sampler.adjacent_pairs)
                probability = branch * Fraction(resolution_count, marks * sampler.count[r])
                probability /= resolution_count
            else:
                probability = branch / prod(map(len, retained))
            for resolutions in product(*retained):
                output = sampler.patch(indices, parts, resolutions).apply(tree)
                law[internal_splits(output)] += probability
    return sampler, law


def check_spectra():
    rng = random.Random(61)
    for n in range(4, 8):
        all_trees = census(n)
        split_sets = {internal_splits(t) for t in all_trees}
        assert len(split_sets) == prod(range(3, 2 * n - 4, 2))
        centers = [all_trees[0]]
        if n >= 6:
            centers.append(max(all_trees, key=lambda t: len(Sampler(t, [1]).adjacent_pairs)))
        for tree in centers:
            old = internal_splits(tree)
            radii_to_test = [set(range(1, n - 2)), {n - 3}]
            if n >= 6:
                radii_to_test.extend(({1, 3}, {2}))
            for radii in radii_to_test:
                sampler, law = exact_mass(tree, radii)
                expected = {splits for splits in split_sets if len(old - splits) in radii}
                assert set(law) == expected
                assert all(probability == Fraction(1, sampler.total)
                           for probability in law.values())
                assert sum(law.values()) == Fraction(len(expected), sampler.total)
                for _ in range(20):
                    output = sampler.sample(rng).apply(tree)
                    assert internal_splits(output) in expected
    print("PASS: every accepted mass is exactly 1/W; independent census through seven leaves")


def check_local_count():
    tree = census(5)[0]
    sampler = Sampler(tree, [2])
    assert len(sampler.adjacent_pairs) == 1
    _, law = exact_mass(tree, {2})
    assert len(law) == 10
    tree = census(6)[0]
    sampler = Sampler(tree, [2])
    indices = next(pair for pair in combinations(range(len(sampler.internal)), 2)
                   if pair not in sampler.adjacent_pairs)
    assert len(sampler.components(indices)) == 2
    print("PASS: ten valid adjacent refinements and independent nonadjacent components")


if __name__ == "__main__":
    check_spectra()
    check_local_count()
