#!/usr/bin/env python3
"""Cross-check supports and minimizers with explicit ancestral labelings."""

from collections import defaultdict
from itertools import product
from random import Random

from solve import Scaffold, eliminate, optimize


def exhaustive_score(edges, leaves, site):
    labels = dict(zip(leaves, site))
    states = sorted(set(site))
    internal = sorted({v for edge in edges for v in edge} - labels.keys())
    best = len(edges)
    for values in product(states, repeat=len(internal)):
        labels.update(zip(internal, values))
        best = min(best, sum(labels[a] != labels[b] for a, b in edges))
    return best


def split_signature(edges, leaves):
    adjacency = defaultdict(set)
    for a, b in edges:
        adjacency[a].add(b)
        adjacency[b].add(a)
    taxa = set(leaves)
    assert {v for v, neighbors in adjacency.items() if len(neighbors) == 1} == taxa
    assert all(len(neighbors) == 3 for v, neighbors in adjacency.items() if v not in taxa)
    assert len(edges) == len(adjacency) - 1
    splits = set()
    for a, b in edges:
        seen = {a, b}
        side = [a]
        for v in side:
            for u in adjacency[v] - seen:
                seen.add(u)
                side.append(u)
        group = taxa.intersection(side)
        splits.add(tuple(sorted(group if leaves[0] in group else taxa - group)))
    return frozenset(splits)


def exercise(edges, sites):
    scaffold = Scaffold(edges)
    variables = tuple(scaffold.domains)
    profiles = list(product(*(range(scaffold.domains[v]) for v in variables)))
    refinements = [scaffold.refine(dict(zip(variables, profile))) for profile in profiles]
    assert len({split_signature(tree, scaffold.leaves) for tree in refinements}) == len(profiles)
    site_scores = []
    for site in sites:
        scores = [exhaustive_score(tree, scaffold.leaves, site) for tree in refinements]
        masks = scaffold.leaf_masks(site)
        expected_support = set()
        for i, vertex in enumerate(variables):
            grouped = {}
            for profile, score in zip(profiles, scores):
                key = profile[:i] + profile[i+1:]
                if key in grouped and grouped[key] != score:
                    expected_support.add(vertex)
                    break
                grouped[key] = score
        assert set(scaffold.support(masks)) == expected_support, (site, expected_support)
        assert scores == [scaffold.score(masks, dict(zip(variables, x))) for x in profiles]
        site_scores.append(scores)

    solution = optimize(scaffold, sites)
    expected = min(map(sum, zip(*site_scores)))
    seeded = [exhaustive_score(solution["edges"], scaffold.leaves, site) for site in sites]
    assert solution["score"] == expected == sum(seeded)
    return len(profiles) * len(sites), len(sites)


def star(d):
    return [(0, leaf) for leaf in range(1, d + 1)]


def module_tree(n):
    """A binary backbone with a degree-four vertex on each original leaf."""
    edges = [(0, 1), (1, 2), (1, 3)]
    for i in range(3, n):
        a, b = edges.pop()
        new = max(max(edge) for edge in [*edges, (a, b)]) + 1
        edges.extend(((a, new), (new, b), (new, new + 1)))
    adjacency = defaultdict(set)
    for a, b in edges:
        adjacency[a].add(b)
        adjacency[b].add(a)
    modules = sorted(v for v in adjacency if len(adjacency[v]) == 1)
    reserved = max(adjacency) + 1
    for i, v in enumerate(modules):
        edges.extend((v, reserved + 3*i + j) for j in range(3))
    scaffold = Scaffold(edges)
    sites = [tuple(int(t in (reserved + 3*i, reserved + 3*i + 1)) for t in scaffold.leaves)
             for i in range(n)]
    solution = optimize(scaffold, sites)
    assert solution["supports"] == [(v,) for v in modules]
    assert solution["induced_width"] == 0 and solution["score"] == n


def factor_test():
    rng = Random(9401)
    domains = {0: 2, 1: 3, 2: 3, 3: 2, 4: 2}
    scopes = [(0, 1), (1, 2), (2, 3), (1,), ()]
    for _ in range(32):
        factors = [(scope, {x: rng.randrange(15) for x in product(*(range(domains[v]) for v in scope))})
                   for scope in scopes]

        def score(profile):
            return sum(values[tuple(profile[v] for v in scope)] for scope, values in factors)

        optimum, witness, width = eliminate(factors, domains)
        expected = min(score(x) for x in product(*(range(domains[v]) for v in domains)))
        assert optimum == score(witness) == expected and width == 1


def main():
    assertions = []
    for d, expected in ((3, 1), (4, 3), (5, 15), (6, 105), (7, 945)):
        tree = Scaffold(star(d))
        assert len(tree.resolvers[0]) == expected
        if d <= 6:
            assertions.append(exercise(star(d), tuple(product(range(2), repeat=d))))

    double = [(0, 1), *((0, i) for i in range(2, 5)), *((1, i) for i in range(5, 8))]
    assertions.append(exercise(double, tuple(product(range(2), repeat=6))))
    third = [(0, 1), (1, 2), *((0, i) for i in range(3, 6)), (1, 6), (1, 7),
             *((2, i) for i in range(8, 11))]
    rng = Random(42901)
    sites = [tuple(rng.randrange(3) for _ in range(8)) for _ in range(24)]
    assertions.append(exercise(third, sites))
    factor_test()
    module_tree(128)
    print({"refinement_site_pairs": sum(a for a, _ in assertions),
           "exact_supports": sum(b for _, b in assertions),
           "factor_tables": 32,
           "independent_polytomies": 128})


if __name__ == "__main__":
    main()
