"""Exhaust five-leaf binary CFN likelihoods on an independent edge grid."""

from itertools import combinations, product
from math import prod

LEAVES = tuple(range(5))
PAIR = tuple(combinations(LEAVES, 2))
SITES = tuple((0, *bits) for bits in product(range(2), repeat=4))
FLIPS = (1, 4, 7)  # Each entry is a change probability on denominator 16.


def graph(cherries):
    a, b = cherries
    center = (set(LEAVES) - set(a) - set(b)).pop()
    return tuple((leaf, node) for group, node in ((a, 5), (b, 6), ((center,), 7))
                 for leaf in group) + ((5, 7), (6, 7))


def pattern_rows(edges, taxa, n_internal):
    projections = tuple((0, *bits) for bits in product(range(2), repeat=len(taxa)-1))
    masks = []
    for pattern in projections:
        exposed = dict(zip(taxa, pattern))
        completions = (exposed | dict(zip(range(5, 5+n_internal), internal))
                       for internal in product(range(2), repeat=n_internal))
        masks.append(tuple(sum((values[a] != values[b]) << i for i, (a, b) in enumerate(edges))
                           for values in completions))
    for flips in product(FLIPS, repeat=len(edges)):
        probabilities = {mask: prod(f if mask & (1 << j) else 16-f
                                    for j, f in enumerate(flips))
                         for mask in range(1 << len(edges))}
        yield tuple(sum(probabilities[mask] for mask in extensions) for extensions in masks)


def trees4(taxa):
    a, b, c, d = taxa
    for left, right in (((a,b), (c,d)), ((a,c), (b,d)), ((a,d), (b,c))):
        yield (left, right), tuple((leaf, node) for group, node in ((left,5), (right,6))
                                  for leaf in group) + ((5,6),)


def project(taxa, pattern):
    return tuple(pattern[i] ^ pattern[taxa[0]] for i in taxa)


def likelihood(arrangements, weights):
    positions = tuple((i, num) for i, num in enumerate(weights) if num)
    return tuple(max(prod(row[i] ** num for i, num in positions) for row in rows)
                 for rows in arrangements)


def evaluate(weights, all_five, all_four):
    quartet_profiles = {}
    for q, (identities, rows) in all_four.items():
        positions = tuple((0, *bits) for bits in product(range(2), repeat=3))
        marginals = [0] * len(positions)
        for pattern, num in zip(SITES, weights):
            marginals[positions.index(project(q, pattern))] += num
        quartet_profiles[q] = dict(zip(identities, likelihood(rows, marginals)))
    full_profiles = dict(zip(all_five, likelihood(all_five.values(), weights)))
    return quartet_profiles, full_profiles


def grids():
    full = {(a,b): tuple(pattern_rows(graph((a,b)), LEAVES, 3))
            for a,b in combinations(PAIR,2) if not set(a) & set(b)}
    quartet = {}
    for q in combinations(LEAVES,4):
        ids, rows = zip(*((p, tuple(pattern_rows(edges, q, 2))) for p, edges in trees4(q)))
        quartet[q] = ids, rows
    return full, quartet
