#!/usr/bin/env python3
"""Exact Kingman-history checks of the three canonical ADR signatures.

The merger process generates laws independently of the invariant/inequality
table and without substituting the published probability polynomials. It uses
the distinct-rate holding-time integral for each specified merger history.
This is a finite cross-check of the biological application, not a Lean proof of
the MSC or a replacement for ADR's general theorem. Standard library only.
"""

from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
import json
from math import comb
from pathlib import Path

from root_margin import canonical, load_tables, local_score


def merge(forest, i, j):
    pair = tuple(sorted((forest[i], forest[j]), key=repr))
    return tuple(sorted([x for k, x in enumerate(forest) if k not in (i, j)] + [pair], key=repr))


def history_weight(n, j, z):
    """Integral for one specified n-to-j merger sequence, with z=exp(-t)."""
    total = F(0)
    for h in range(j, n+1):
        denominator = 1
        for k in range(j, n+1):
            if k != h:
                denominator *= comb(k, 2)-comb(h, 2)
        total += z ** comb(h, 2) / denominator
    return total


@lru_cache(None)
def evolve(forest, z):
    histories = {forest: F(1)}
    out = defaultdict(F)
    for j in range(len(forest), 0, -1):
        weight = history_weight(len(forest), j, z)
        nxt = defaultdict(F)
        for state, count in histories.items():
            out[state] += count*weight
            for i, k in combinations(range(j), 2):
                nxt[merge(state, i, k)] += count
        histories = nxt
    assert sum(out.values()) == 1 and min(out.values()) >= 0
    return tuple(out.items())


@lru_cache(None)
def ancestral(forest):
    states = {forest: F(1)}
    for j in range(len(forest), 1, -1):
        nxt = defaultdict(F)
        for state, mass in states.items():
            for i, k in combinations(range(j), 2):
                nxt[merge(state, i, k)] += mass/comb(j, 2)
        states = nxt
    return tuple((state[0], mass) for state, mass in states.items())


def gene_cherries(tree):
    universe = frozenset(range(5))
    splits = set()

    def leaves(t):
        if isinstance(t, int):
            return frozenset([t])
        leafset = leaves(t[0]) | leaves(t[1])
        if len(leafset) == 2:
            splits.add(leafset)
        if len(leafset) == 3:
            splits.add(universe-leafset)
        return leafset

    assert leaves(tree) == universe and len(splits) == 2
    return frozenset(splits)


def kingman_law(tree, lengths, topology_index):
    """Internal nonroot edges get the three positive lengths in postorder."""
    values = iter(lengths)

    def descend(t, is_root=False):
        if isinstance(t, int):
            return {(t,): F(1)}
        left, right = descend(t[0]), descend(t[1])
        joined = defaultdict(F)
        for a, pa in left.items():
            for b, pb in right.items():
                joined[tuple(sorted(a+b, key=repr))] += pa*pb
        if is_root:
            return joined
        z = next(values)
        out = defaultdict(F)
        for forest, mass in joined.items():
            for after, conditional in evolve(forest, z):
                out[after] += mass*conditional
        return out

    root = descend(tree, True)
    assert next(values, None) is None
    law = [F(0)]*15
    rooted_genes = set()
    for forest, mass in root.items():
        for gene, conditional in ancestral(forest):
            rooted_genes.add(gene)
            law[topology_index[gene_cherries(gene)]] += mass*conditional
    assert len(rooted_genes) == 105 and sum(law) == 1 and min(law) > 0
    return law


def main():
    records, lookup, topology_index = load_tables()
    shapes = [((((0, 1), 2), 3), 4), (((0, 1), 2), (3, 4)), (((0, 1), (3, 4)), 2)]
    laws = comparisons = 0
    for tree in shapes:
        rid = lookup[canonical(tree)]
        true = records[rid]
        for lengths in product([F(1, 4), F(1, 2), F(3, 4)], repeat=3):
            law = kingman_law(tree, lengths, topology_index)
            assert all(law[i] == law[j] for i, j in true['equal_pairs'])
            gap = min(law[i]-law[j] for i, j in true['greater_pairs'])
            assert gap > 0
            # A genuine nonnegative zero-sum perturbation inside the guaranteed ball.
            radius = min(gap/5, min(law)/2)
            perturb = [radius if i % 2 else -radius for i in range(14)] + [F(0)]
            empirical = [p+d for p, d in zip(law, perturb)]
            assert sum(empirical) == 1 and min(empirical) > 0
            assert local_score(true, empirical, 5*radius) <= 2*radius
            for sid, false in enumerate(records):
                if sid != rid:
                    assert local_score(false, empirical, 5*radius) >= 3*radius
                    comparisons += 1
            laws += 1
    results = {'status': 'passed', 'lean_compiled': False,
               'exact_positive_length_laws': laws, 'shapes': 3,
               'rooted_gene_topologies_per_law': 105,
               'wrong_score_comparisons': comparisons,
               'method': 'independent labeled Kingman merger histories; rational arithmetic'}
    text = json.dumps(results, indent=2)+'\n'
    Path(__file__).with_name('msc_results.json').write_text(text)
    print(text, end='')


if __name__ == '__main__':
    main()
