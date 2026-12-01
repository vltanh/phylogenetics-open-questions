#!/usr/bin/env python3
"""Independent finite checks of cyclic counting and exact conditional weights."""
from fractions import Fraction
from itertools import product
from pathlib import Path
from random import Random
import json

from ppm_cyclic import GeneralInstance, count_tables, require_parent


def all_trees(n):
    for ps in product(*[[v for v in range(n+1) if v != u]
                        for u in range(1, n+1)]):
        p = (0,) + ps
        rooted = True
        for u in range(1, n+1):
            v = u
            for _ in range(n):
                v = p[v]
            if v != 0:
                rooted = False
        if rooted:
            yield p


def filtered_trees(factors):
    n = len(factors)-1
    for p in all_trees(n):
        masks = [sum(1 << (u-1) for u in range(1, n+1) if p[u] == v)
                 for v in range(n+1)]
        if all(factors[v][masks[v]] for v in range(n+1)):
            yield p


def frequency_trees(instance):
    # Recompute every child sum directly, independently of all subset tables.
    for p in all_trees(instance.n):
        if all(sum(instance.f[u][s] for u in range(1, instance.N) if p[u] == v)
               <= instance.f[v][s]
               for v in range(instance.N) for s in range(instance.m)):
            yield p


def verify():
    rng = Random(2018111)
    filters = frequency_cases = marginals = exact_paths = samples = 0
    for n in range(1, 6):
        for _ in range(20):
            a = [[int((v == 0 or not (C & (1 << (v-1)))) and rng.randrange(3) != 0)
                  for C in range(1 << n)] for v in range(n+1)]
            assert count_tables(a)[0] == len(list(filtered_trees(a)))
            filters += 1
    cayley = 0
    for n in range(1, 7):
        a = [[int(v == 0 or not (C & (1 << (v-1))))
              for C in range(1 << n)] for v in range(n+1)]
        assert count_tables(a)[0] == (n+1) ** (n-1)
        cayley += 1
    # Permitting self loops in the intermediate maps must not create trees.
    for n in range(1, 6):
        assert count_tables([[1] * (1 << n) for _ in range(n+1)])[0] == (n+1) ** (n-1)
    # Root only, including a local root predicate that rejects the empty set.
    assert count_tables([[1]])[0] == 1
    assert count_tables([[0]])[0] == 0
    cases = [([['1'], ['1'], ['0'], ['0']], 0),
             ([['0'], ['0'], ['0'], ['0']], 2),
             ([['1/2'], ['1/2'], ['1/2']], 1),
             ([['0']], 0)]
    for n in range(1, 5):
        for _ in range(8):
            f = [['1', '1']] + [[str(Fraction(rng.randrange(5), 4))
                                    for _ in range(2)] for _ in range(n)]
            root = rng.randrange(n+1)
            f[0], f[root] = f[root], f[0]
            cases.append((f, root))
    for frequencies, root in cases:
        instance = GeneralInstance(frequencies, root)
        trees = list(frequency_trees(instance))
        K = instance.count()
        assert K == len(trees)
        frequency_cases += 1
        if not K:
            continue
        edge_probs = instance.edge_marginals()
        for c in range(1, instance.N):
            for v in range(instance.N):
                if c == v:
                    continue
                exact = Fraction(sum(p[c] == v for p in trees), K)
                assert edge_probs[instance.order[v], instance.order[c]] == exact
                marginals += 1
        for p in trees:
            current = instance.base
            probability = Fraction(1)
            previous = K
            for child in range(1, instance.N):
                candidates = [require_parent(current, child, v)
                              for v in range(instance.N) if v != child]
                assert sum(instance.count(a) for a in candidates) == previous
                current = require_parent(current, child, p[child])
                following = instance.count(current)
                probability *= Fraction(following, previous)
                previous = following
            assert previous == 1 and probability == Fraction(1, K)
            exact_paths += 1
        for _ in range(3):
            assert instance.validate(instance.sample(rng))
            samples += 1
    # Exercise all three public local restrictions together with original root 2.
    instance = GeneralInstance([['0']] * 4, root=2)
    factors = instance.factors(forced={0: 2}, forbidden=[(3, 1)],
                               child_sets={1: [[], [3]], 2: [[0], [0, 1]]})
    restricted = []
    for p in frequency_trees(instance):
        original = {instance.order[c]: instance.order[p[c]]
                    for c in range(1, instance.N)}
        children = lambda v: {c for c, parent in original.items() if parent == v}
        if (original[0] == 2 and original[1] != 3 and
                children(1) in (set(), {3}) and children(2) in ({0}, {0, 1})):
            restricted.append(p)
    restricted_count = instance.count(factors)
    assert restricted_count == len(restricted) > 0
    for p in restricted:
        current, previous, probability = factors, restricted_count, Fraction(1)
        for child in range(1, instance.N):
            assert sum(instance.count(require_parent(current, child, v))
                       for v in range(instance.N) if v != child) == previous
            current = require_parent(current, child, p[child])
            following = instance.count(current)
            probability *= Fraction(following, previous)
            previous = following
        assert previous == 1 and probability == Fraction(1, restricted_count)
    for _ in range(10):
        assert instance.validate(instance.sample(rng, factors), factors)
    report = dict(status='passed', arbitrary_local_filter_cases=filters,
                  cayley_regressions=cayley, empty_ground_set_cases=2,
                  exact_frequency_cases=frequency_cases,
                  exact_edge_marginals=marginals,
                  exact_uniform_tree_probabilities=exact_paths,
                  valid_sampled_trees=samples,
                  self_loop_intermediate_cases=5,
                  combined_restriction_cases=1,
                  restricted_exact_uniform_tree_probabilities=restricted_count,
                  restricted_sampled_trees=10,
                  lean_compiled=False)
    (Path(__file__).parent/'cyclic-verification-results.json').write_text(
        json.dumps(report, indent=2)+'\n')
    print(json.dumps(report, indent=2))


if __name__ == '__main__':
    verify()
