"""Compare the SAT encoding and tree DP against explicit small event trees."""
from __future__ import annotations

from itertools import product
from random import Random

from noisy_pph import parse_cost, score_tree, solve


def small_trees(width):
    for parents in product(range(width + 1), repeat=width):
        if any(child == parent for child, parent in enumerate(parents, 1)):
            continue
        reached = {0}
        while True:
            added = {child for child, parent in enumerate(parents, 1) if parent in reached}
            if added <= reached:
                break
            reached.update(added)
        if len(reached) == width + 1:
            yield parents


def choices(parents, root):
    root = tuple(root)
    width = len(root)
    labels = []
    for node in range(width + 1):
        label = list(root)
        while node:
            label[node - 1] = 1 - label[node - 1]
            node = parents[node - 1]
        labels.append(tuple(label))
    return {
        tuple((a if a == b else 2) for a, b in zip(first, second))
        for first in labels
        for second in labels
    }


def explicit_cost(data, possible):
    total = 0
    for row in data:
        costs = list(map(parse_cost, row))
        options = [tuple(cell[state] for cell, state in zip(costs, call)) for call in possible]
        minimum = min((sum(option) for option in options if None not in option), default=None)
        if minimum is None:
            return None
        total += minimum
    return total


def verify_case(data, root, *, fixed_checks=False):
    width = len(data[0])
    roots = list(product((0, 1), repeat=width)) if root is None else [root]
    candidates = []
    for parents in small_trees(width):
        for bits in roots:
            cost = explicit_cost(data, choices(parents, bits))
            if fixed_checks:
                assert score_tree(data, parents, bits) == cost
            if cost is not None:
                candidates.append(cost)
    best = min(candidates, default=None)
    for eager in (False, True):
        result = solve(data, root, eager=eager)
        assert (None if result is None else result["cost"]) == best
        if result is None:
            continue
        tree = result["tree"]
        assert len({edge[2] for edge in tree["edges"]}) == len(tree["edges"])
        for parent, child, site in tree["edges"]:
            changed = [j for j, (a, b) in enumerate(zip(tree["vertices"][parent], tree["vertices"][child])) if a != b]
            assert changed == [site]
        assert [tuple(tree["vertices"][j] for j in pair) for pair in tree["samples"]] == result["haplotypes"]


def seeded_tables():
    generator = Random(536701)
    for _ in range(240):
        width = generator.randrange(1, 4)
        row_count = generator.randrange(1, 5)
        data = [
            [
                (generator.choice((None, 0, 1, 4)), generator.choice((None, 0, 2)), generator.choice((None, 0, 3)))
                if generator.random() < 0.5
                else generator.choice((0, 1, 2, None))
                for _ in range(width)
            ]
            for _ in range(row_count)
        ]
        root = None if generator.randrange(2) else tuple(generator.randrange(2) for _ in range(width))
        yield data, root


def medium_case():
    generator = Random(82125)
    width = 14
    parents = tuple(generator.randrange(j + 1) for j in range(width))
    options = sorted(choices(parents, (0,) * width))
    data = [list(generator.choice(options)) for _ in range(28)]
    # Add three substitutions of reported genotype calls and six missing calls.
    for i, j in ((1, 4), (7, 2), (13, 9)):
        data[i][j] = (data[i][j] + 1) % 3
    for i, j in ((0, 1), (3, 3), (7, 11), (15, 6), (20, 10), (25, 8)):
        data[i][j] = None
    lazy = solve(data, (0,) * width)
    eager = solve(data, (0,) * width, eager=True)
    assert lazy["cost"] == eager["cost"] <= 3
    print("14 sites, 28 samples:", lazy["cost"], "optimal cost,",
          lazy["site_pair_blocks"], "of", eager["site_pair_blocks"], "pair blocks")


if __name__ == "__main__":
    count = 0
    for flat in product((0, 1, 2, None), repeat=4):
        rows = [flat[:2], flat[2:]]
        for root in (None, (0, 0), (1, 0)):
            verify_case(rows, root)
            count += 1
    for rows, root in seeded_tables():
        verify_case(rows, root, fixed_checks=True)
        count += 1
    print(count, "cases against explicit event trees")
    medium_case()
