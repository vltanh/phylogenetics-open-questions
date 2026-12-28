"""Exact full-gene checks of clade expansion, restriction and isolation tails.

The Kingman-history engine is independent of the fifteen-cell formula.  This
script enumerates all full six- and seven-taxon gene outcomes, retaining the
additional taxa when testing the claimed good-event channel factorization.
"""

from collections import defaultdict
from decimal import Decimal, localcontext
from fractions import Fraction as F
from math import comb
from pathlib import Path
import json

from root_test import CHERRIES, law
from verify import canonical_forest, dec, evolve, introduce, lineages


def bipartition(side, leaves):
    a, b = tuple(sorted(side)), tuple(sorted(leaves - set(side)))
    if min(len(a), len(b)) < 2:
        return None
    return min((a, b), key=lambda x: (len(x), x))


def unrooted(tree, leaves):
    answer = set()

    def walk(node):
        if isinstance(node, int):
            return {node}
        side = walk(node[0]) | walk(node[1])
        split = bipartition(side, leaves)
        if split is not None:
            answer.add(split)
        return side

    assert walk(tree) == leaves
    assert len(answer) == len(leaves) - 3
    return tuple(sorted(answer))


def restrict(outcome, keep):
    answer = set()
    for side in outcome:
        split = bipartition(set(side) & keep, keep)
        if split is not None:
            answer.add(split)
    assert len(answer) == len(keep) - 3
    return tuple(sorted(answer))


def graft(core, tree, clade, leaves):
    answer = set()
    for side in core:
        side = set(side)
        if 0 in side:
            side = (side - {0}) | clade
        answer.add(bipartition(side, leaves))

    def walk(node):
        if isinstance(node, int):
            return {node}
        side = walk(node[0]) | walk(node[1])
        answer.add(bipartition(side, leaves))
        return side

    assert walk(tree) == clade
    answer.discard(None)
    assert len(answer) == len(leaves) - 3
    return tuple(sorted(answer))


def core_completion(initial, X, Y, Z, leaves, swapped=False):
    d, e = (4, 3) if swapped else (3, 4)
    dist = evolve(introduce(initial, 1), X)
    dist = evolve(introduce(dist, 2), Y)
    dist = evolve(introduce(dist, d), Z)
    dist = evolve(introduce(dist, e), F(0))
    out = defaultdict(F)
    for forest, prob in dist.items():
        assert len(forest) == 1
        out[unrooted(forest[0], leaves)] += prob
    return dict(out)


def dict_affinity(p, q):
    return sum((dec(p.get(out, F(0)) * q.get(out, F(0))).sqrt()
                for out in p.keys() | q.keys()), Decimal(0))


def run():
    tail_checks = 0
    for k in range(2, 26):
        coefficient = F(3 * (k - 1), k + 1)
        moment = F(1)
        for j in range(3, k + 1):
            moment *= F(comb(j, 2), comb(j, 2) - 1)
        assert moment == coefficient and 1 <= coefficient < 3
        for T in (F(1, 2), F(1, 3), F(9, 10), F(1, 50)):
            failure = 1 - lineages(k, 1, T)
            assert 0 <= failure <= 1
            assert failure <= coefficient * T
            tail_checks += 1

    X = Y = Z = F(1, 2)
    p, q = law(X, Y, 1 - Z**6)
    eps = X * Y**5 * (1 - Z**6)**2
    beta_core = sum((dec(a * b).sqrt() for a, b in zip(p, q)), Decimal(0))
    core_outcomes = [tuple(sorted(pair)) for pair in CHERRIES]
    keep = set(range(5))
    rows = []
    for k in (2, 3):
        leaves = set(range(k + 4))
        clade = {0} | set(range(5, k + 4))
        if k == 2:
            entrance = {canonical_forest((0, 5)): F(1)}
        else:
            # A resolved three-species clade: ((a,a2):log(3),a3).
            entrance = introduce(evolve({(0, 5): F(1)}, F(1, 3)), 6)
        for T in (F(1, 2), F(1, 16384)):
            stem = evolve(entrance, T)
            good = {forest: prob for forest, prob in stem.items() if len(forest) == 1}
            bad = {forest: prob for forest, prob in stem.items() if len(forest) > 1}
            good_mass = sum(good.values(), F(0))
            failure = sum(bad.values(), F(0))
            assert good_mass + failure == 1
            assert failure <= F(3 * (k - 1), k + 1) * T
            full = []
            for swapped, core_prob in ((False, p), (True, q)):
                dist = core_completion(stem, X, Y, Z, leaves, swapped)
                dist_good = core_completion(good, X, Y, Z, leaves, swapped)
                dist_bad = core_completion(bad, X, Y, Z, leaves, swapped)
                assert sum(dist.values(), F(0)) == 1
                for out in dist:
                    assert dist[out] == dist_good.get(out, 0) + dist_bad.get(out, 0)

                # Build the good full law directly from the *unrooted* core law
                # and the conditional rooted clade law, rather than reusing its
                # generating rooted core histories.
                via_channel = defaultdict(F)
                for i, core_out in enumerate(core_outcomes):
                    for forest, mass in good.items():
                        out = graft(core_out, forest[0], clade, leaves)
                        via_channel[out] += core_prob[i] * mass
                assert dict(via_channel) == dist_good

                marginal = defaultdict(F)
                for out, prob in dist.items():
                    marginal[restrict(out, keep)] += prob
                assert tuple(marginal[out] for out in core_outcomes) == core_prob
                full.append(dist)

            beta_full = dict_affinity(*full)
            tolerance = Decimal('1e-65')
            assert dec(good_mass) * beta_core <= beta_full + tolerance
            assert beta_full <= beta_core + tolerance
            # At these finite stems, added observations do help: the proof
            # controls that help rather than assuming information equality.
            assert beta_full < beta_core
            budget = 3 * T <= eps / 24
            if budget:
                assert failure <= eps / 24
                assert Decimal(1) - dec(eps / 12) <= beta_full
            rows.append({
                'taxa': k + 4, 'stem_exp_minus_t': str(T),
                'full_topology_outcomes': len(full[0]),
                'failure_probability': str(failure),
                'full_affinity': str(beta_full),
                'core_affinity': str(beta_core),
                'uniform_stem_budget_met': budget,
            })
    result = {
        'exact_collapse_tail_checks': tail_checks,
        'expanded_candidate_models': 2 * len(rows),
        'full_gene_observation_experiments': rows,
        'Lean': 'source reviewed; compilation and kernel checks not run',
    }
    Path(__file__).with_name('expansion_results.json').write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps(result, indent=2))


if __name__ == '__main__':
    with localcontext() as context:
        context.prec = 80
        run()
