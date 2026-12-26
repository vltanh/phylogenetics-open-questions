#!/usr/bin/env python3
"""Independent bounded-history optima and literal DP witness checks.

The reference enumerator expands actual loss, observed-tip, duplication and
speciation constructors, retaining only observed projections that can occur
in the input gene tree. It does not use frontiers or the DP transition rule.
"""
from fractions import Fraction
from functools import lru_cache
from pathlib import Path
import json
import random

from frontier_solver import canonical, leaf, solve
from solver import inspect_history, value


def merge(a, b):
    if a is None:
        return b
    if b is None:
        return a
    return canonical((a, b))


def subtrees(t):
    return {t} if leaf(t) else {t} | subtrees(t[0]) | subtrees(t[1])


def tip_count(t):
    return 1 if leaf(t) else tip_count(t[0]) + tip_count(t[1])


def all_ordered_trees(labels):
    if len(labels) == 1:
        return [labels[0]]
    return [(a, b) for k in range(1, len(labels))
            for a in all_ordered_trees(labels[:k]) for b in all_ordered_trees(labels[k:])]


def raw_signatures(S, G, budget):
    """Literal event-count signatures of every history with at most budget D."""
    G = canonical(G)
    cells = tuple(sorted(subtrees(S), key=repr))
    zero = (0,) * len(cells)
    index = {s: i for i, s in enumerate(cells)}
    allowed = subtrees(G) | {None}

    def one(s):
        return tuple(int(i == index[s]) for i in range(len(cells)))

    def add(a, b):
        return tuple(x+y for x, y in zip(a, b))

    @lru_cache(None)
    def table(s, d):
        out = set()
        if d == 0:
            out.add((None, zero, one(s)))
            if leaf(s):
                out.add((s, zero, zero))
        if not leaf(s):
            for i in range(d+1):
                for a, da, la in table(s[0], i):
                    for b, db, lb in table(s[1], d-i):
                        g = merge(a, b)
                        if g in allowed:
                            out.add((g, add(da, db), add(la, lb)))
        if d:
            for i in range(d):
                for a, da, la in table(s, i):
                    for b, db, lb in table(s, d-1-i):
                        g = merge(a, b)
                        if g in allowed:
                            out.add((g, add(one(s), add(da, db)), add(la, lb)))
        return frozenset(out)

    result = set()
    for d in range(budget+1):
        result.update((ds, ls) for g, ds, ls in table(S, d) if g == G)
    return result, sum(len(table(S, d)) for d in range(budget+1))


def signature_cost(signature, d, loss, c):
    ds, ls = signature
    discount = max(0, d+loss-c)
    return d*sum(ds) + loss*sum(ls) - discount*sum(min(x, y) for x, y in zip(ds, ls))


def check_witness(S, G, weights, result):
    observed, events = inspect_history(S, result['history'])
    assert canonical(observed) == canonical(G)
    assert value(S, result['history'], result['pairing'], *weights) == result['value']
    assert result['duplications'] == len(events['D'])
    assert result['losses'] == len(events['L'])
    assert result['conversions'] == len(result['pairing'])


def run():
    rng = random.Random(2019)
    weights = [(0,0,0), (2,1,1), (1,7,2), (5,0,0), (1,4,7), (1,1,1), (7,1,2),
               (Fraction(2,3), Fraction(7,5), Fraction(1,11))]
    instances = []
    for n in range(1,5):
        for _ in range(4):
            G = rng.choice(all_ordered_trees(tuple(rng.randrange(2) for _ in range(n))))
            instances.append(((0,1), G))
    instances.extend([((0,1),((0,0),(1,1))), ((0,(1,2)),(0,(1,2))),
                      ((0,(1,2)),((0,1),2))])
    states = comparisons = witnesses = normal_comparisons = 0
    for S, G in instances:
        signatures, count = raw_signatures(S, G, 2*tip_count(G)-2)
        states += count
        for w in weights:
            expected = min(signature_cost(x, *w) for x in signatures)
            general = solve(S, G, *w, mode='general')
            check_witness(S, G, w, general)
            assert general['value'] == expected, (S, G, w, general['value'], expected)
            comparisons += 1
            witnesses += 1
            if w[2] >= w[0]:
                normal = solve(S, G, *w, mode='lca_extension')
                check_witness(S, G, w, normal)
                assert normal['value'] == expected
                normal_comparisons += 1
                witnesses += 1

    # Directly check a few costs beyond the proposed duplication cutoff.
    beyond = 0
    for S, G in [((0,1),0), ((0,1),(0,1)), ((0,1),(0,0)), ((0,(1,2)),1)]:
        signatures, _ = raw_signatures(S, G, 2*tip_count(G))
        for w in weights:
            assert solve(S, G, *w)['value'] == min(signature_cost(x, *w) for x in signatures)
            beyond += 1

    # Larger independent comparisons of both implementations of the normal cone.
    random_normal = 0
    for _ in range(32):
        species_labels = list(range(rng.randrange(2,6)))
        rng.shuffle(species_labels)
        S = rng.choice(all_ordered_trees(tuple(species_labels)))
        labels = tuple(rng.choice(species_labels) for _ in range(rng.randrange(1,8)))
        G = rng.choice(all_ordered_trees(labels))
        d, loss = rng.randrange(5), rng.randrange(6)
        c = d + rng.randrange(5)
        general, normal = solve(S,G,d,loss,c,mode='general'), solve(S,G,d,loss,c,mode='lca_extension')
        assert general['value'] == normal['value'], (S,G,(d,loss,c))
        check_witness(S,G,(d,loss,c),general)
        check_witness(S,G,(d,loss,c),normal)
        random_normal += 1
        witnesses += 2

    # A case whose optimum requires an actual hidden duplication.
    hidden = solve((0,1),((0,0),(1,1)),4,1,0)
    assert hidden['value'] == 4 and hidden['duplications'] == 3 and hidden['conversions'] == 2
    report = dict(status='passed', seed=2019, literal_raw_states=states,
                  bounded_history_optimum_comparisons=comparisons,
                  checked_reconstructed_histories=witnesses,
                  normal_cone_exact_comparisons=normal_comparisons,
                  additional_random_normal_comparisons=random_normal,
                  beyond_duplication_cutoff_comparisons=beyond,
                  required_hidden_duplication_witness=True,
                  scope='Exact rational computations; not a Lean refinement or a proof of the general recurrence.')
    (Path(__file__).with_name('frontier-results.json')).write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report,indent=2))


if __name__ == '__main__':
    run()
