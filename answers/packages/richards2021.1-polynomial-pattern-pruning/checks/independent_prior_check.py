#!/usr/bin/env python3
"""Independent exact oracle: labeled gene partitions and exponential races.

This oracle never uses the charge-count generator, interpolation, or symbolic
edge expansion. It retains zero-charge lineages and integrates each shared
species waiting time with a positive triangular resolvent. Two-site checks
also verify that shared-age evidence differs from a product of marginals.
"""
from __future__ import annotations

from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
import json
from pathlib import Path

from pruning import Node, canonical
import prior


@lru_cache(None)
def partitions(n):
    start = tuple(1 << i for i in range(n))
    seen, todo = {start}, [start]
    while todo:
        p = todo.pop()
        for a, b in combinations(p, 2):
            q = tuple(sorted((set(p) - {a, b}) | {a | b}))
            if q not in seen:
                seen.add(q)
                todo.append(q)
    return tuple(sorted(seen, key=lambda p: (len(p), p)))


def xor_charge(mask, g):
    value = 0
    for i, charge in enumerate(g):
        if mask & (1 << i):
            value ^= charge
    return value


def charge_assignments(n):
    for prefix in product(range(4), repeat=n-1):
        last = 0
        for x in prefix:
            last ^= x
        yield prefix + (last,)


def populations(tree):
    order = {name: i for i, name in enumerate(tree.taxa)}
    nodes = []
    def visit(node, parent_rank):
        mask = sum(1 << order[name] for name in node.taxa)
        if parent_rank is not None:
            nodes.append((int(node.age), parent_rank, mask, node.c, node.r))
        for ch in node.children:
            visit(ch, int(node.age))
    visit(tree, None)
    return [tuple((mask, c, r) for lo, hi, mask, c, r in nodes if lo <= j < hi)
            for j in range(len(tree.taxa)-1)]


def compatible(p, pops):
    return all(any(block & mask == block for mask, _, _ in pops) for block in p)


def race_terms(p, g, pops):
    mutation = F(0)
    mergers = []
    for mask, c, r in pops:
        blocks = [b for b in p if b & mask == b]
        mutation += r * sum(xor_charge(b, g) != 0 for b in blocks)
        for a, b in combinations(blocks, 2):
            mergers.append((tuple(sorted((set(p)-{a, b}) | {a | b})), c))
    return mutation, mergers


def coefficient(tree, gamma, chars):
    """A joint Fourier coefficient for independent genes sharing species ages."""
    n, m = len(tree.taxa), len(chars)
    parts = partitions(n)
    root_pop = ((2**n-1, tree.c, tree.r),)
    roots = []
    for g in chars:
        values = {}
        for p in parts:
            if len(p) == 1:
                values[p] = F(int(xor_charge(p[0], g) == 0))
                continue
            mutation, mergers = race_terms(p, g, root_pop)
            values[p] = sum((c*values[q] for q, c in mergers), F(0)) / (
                mutation + sum((c for _, c in mergers), F(0)))
        roots.append(values)
    states = tuple(sorted(product(parts, repeat=m), key=lambda z: sum(map(len, z))))
    future = {}
    for state in states:
        value = F(1)
        for i, p in enumerate(state):
            value *= roots[i][p]
        future[state] = value
    for pops, rate in reversed(tuple(zip(populations(tree), gamma))):
        values = {}
        for state in states:
            if not all(compatible(p, pops) for p in state):
                continue
            numerator, denominator = rate*future[state], rate
            for site, p in enumerate(state):
                mutation, mergers = race_terms(p, chars[site], pops)
                denominator += mutation + sum((c for _, c in mergers), F(0))
                for q, c in mergers:
                    child = state[:site] + (q,) + state[site+1:]
                    numerator += c*values[child]
            values[state] = numerator/denominator
        future = values
    singleton = tuple(1 << i for i in range(n))
    return future[(singleton,)*m]


def sign(g, pattern):
    return -1 if sum((a & b).bit_count() for a, b in zip(g, pattern)) % 2 else 1


def joint_probability(tree, gamma, patterns):
    n, m = len(tree.taxa), len(patterns)
    total = F(0)
    for chars in product(tuple(charge_assignments(n)), repeat=m):
        weight = 1
        for g, p in zip(chars, patterns):
            weight *= sign(g, p)
        total += weight*coefficient(tree, gamma, chars)
    return total/F(4**(n*m))


def node(name='', rank=0, children=(), c=F(1), r=F(1)):
    return Node(name, F(rank), c, r, children)


def run():
    a, b, c, d, e = (node(x) for x in 'abcde')
    left_five = node(rank=2, children=(a, b), c=F(2), r=F(3,2))
    cherry_five = node(rank=1, children=(d, e), c=F(3,2), r=F(2))
    right_five = node(rank=3, children=(c, cherry_five))
    five = node(rank=4, children=(left_five, right_five), c=F(2), r=F(1,2))
    cases = [
        ('three', node(rank=2, children=(a, node(rank=1, children=(b, c))))),
        ('four_asymmetric', node(rank=3, children=(a, node(rank=2, children=(b, node(rank=1, children=(c, d))))))),
        ('four_balanced', node(rank=3, children=(node(rank=1, children=(a, b)), node(rank=2, children=(c, d))))),
        ('five_population_rates', five),
    ]
    records = []
    for name, tree in cases:
        n = len(tree.taxa)
        gamma = tuple(F(k, 3) for k in range(n, 1, -1))
        chars = tuple(charge_assignments(n))
        coefficients = [coefficient(tree, gamma, (g,)) for g in chars]
        patterns = sorted(set(canonical(p) for p in product(range(4), repeat=n)))
        for p in patterns:
            expected = sum((sign(g, p)*v for g, v in zip(chars, coefficients)), F(0))/4**n
            observed = prior.integrate(prior.site_polynomial(tree, p), gamma)
            assert observed == expected, (name, p, observed, expected)
            assert observed > 0
        records.append({'case': name, 'taxa': n, 'fourier_coefficients': len(chars),
                        'canonical_patterns_compared': len(patterns), 'exact_match': True})

    tree = cases[0][1]
    gamma = (F(1), F(2,3))
    patterns = ((0, 0, 0), (0, 1, 2))
    expected = joint_probability(tree, gamma, patterns)
    polys = [prior.site_polynomial(tree, p) for p in patterns]
    shared = prior.integrate(prior.poly_product(*polys), gamma)
    lily = prior.integrate(polys[0], gamma)*prior.integrate(polys[1], gamma)
    assert expected == shared and shared != lily
    for n, histories, topologies in [(2, 1, 1), (3, 3, 3), (4, 18, 15), (5, 180, 105)]:
        trees = list(prior.ranked_histories(tuple('abcde'[:n])))
        assert len(trees) == histories
        assert len(set(prior.shape_key(t) for t in trees)) == topologies
    return {'oracle': 'labeled gene partitions with positive exponential-race recursion',
            'tables': records, 'shared_age_two_site_exact': str(shared),
            'product_of_site_marginals': str(lily),
            'shared_age_matches_joint_gene_oracle': True,
            'ranked_history_counts_2_to_5': [1, 3, 18, 180],
            'rooted_topology_counts_2_to_5': [1, 3, 15, 105]}


if __name__ == '__main__':
    result = run()
    destination = Path(__file__).with_name('independent-prior-results.json')
    destination.write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps(result, indent=2))
