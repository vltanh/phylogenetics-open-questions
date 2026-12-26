#!/usr/bin/env python3
"""Independent enumeration and exact choice probabilities for the specialization."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import product
from math import comb, factorial
from pathlib import Path
from random import Random
import json

from ppm_two_profiles import TwoProfileInstance, lah_weights, orient, prufer_tree


def feasible(f, root, parents):
    """Direct child sums and bounded ancestor walks; no sampler's validator."""
    n = len(f)
    if set(parents) != set(range(n)) - {root}:
        return False
    for child in parents:
        v = child
        for _ in range(n):
            if v == root:
                break
            v = parents[v]
        if v != root:
            return False
    return all(sum(f[c][s] for c in parents if parents[c] == v) <= f[v][s]
               for v in range(n) for s in range(len(f[0])))


def actual_choice_probability(instance, parents):
    """Recover every chain, count its permutation/cut preimages exactly."""
    x = instance
    q, z = len(x.positive), len(x.zeros)
    if not q:
        return Q(1) if z == 1 else Q(1, z**(z-2))
    top, bottom = set(x.top), set(x.bottom)
    children = {p: [] for p in x.positive}
    for child in x.positive:
        if child != x.root:
            assert parents[child] in children
            children[parents[child]].append(child)
    current, seen_top = x.root, {x.root}
    while True:
        following = [c for c in children[current] if c in top]
        if not following:
            break
        assert len(following) == 1 and len(children[current]) == 1
        current = following[0]
        assert current not in seen_top
        seen_top.add(current)
    assert seen_top == top
    roots = children[current]
    assert all(c in bottom for c in roots)
    seen_bottom = set()
    for root in roots:
        v = root
        while True:
            assert v not in seen_bottom and v in bottom
            seen_bottom.add(v)
            assert len(children[v]) <= 1
            if not children[v]:
                break
            v = children[v][0]
    assert seen_bottom == bottom
    probability = Q(1, factorial(len(top)-1))
    if bottom:
        ell, b = len(roots), len(bottom)
        assert 1 <= ell <= x.capacity
        weight = factorial(b)*comb(b-1, ell-1)//factorial(ell)
        probability *= Q(weight, sum(x.weights))
        # An unordered bundle has ell! permutation-and-cut representations.
        probability *= Q(factorial(ell), factorial(b)*comb(b-1, ell-1))
    if z:
        probability /= q*(q+z)**(z-1)
    return probability


def check_prufer_weights(q, z):
    """Enumerate the actual weighted codes and every positive endpoint choice."""
    sink, positives, zeros = -1, tuple(range(q)), tuple(range(q, q+z))
    distribution = defaultdict(Q)
    for sequence in product((sink,)+zeros, repeat=z-1):
        probability = Q(1)
        for vertex in sequence:
            probability *= Q(q if vertex == sink else 1, q+z)
        forest = orient(prufer_tree([sink]+list(zeros), sequence), sink)
        roots = sorted(c for c, p in forest.items() if p == sink)
        for attachments in product(positives, repeat=len(roots)):
            parents = dict(forest)
            parents.update(zip(roots, attachments))
            assert all(p in positives+zeros for p in parents.values())
            for child in zeros:
                v = child
                for _ in range(z):
                    v = parents[v]
                    if v in positives:
                        break
                assert v in positives
            distribution[tuple(sorted(parents.items()))] += probability/Q(q**len(roots))
    count = q*(q+z)**(z-1)
    assert len(distribution) == count
    assert all(p == Q(1, count) for p in distribution.values())
    assert sum(distribution.values()) == 1
    return len(distribution)


def main():
    cases = []
    for a in range(1, 4):
        for b in range(5):
            for z in range(3):
                if a+b+z <= 7:
                    cases.append(([['1']]*a+[['1/3']]*b+[['0']]*z, 0))
    cases += [([['1','1']]*2+[['1/2','0']]*3+[['0','0']], 1),
              ([['1','1']]+[['3/4','1/4']]*3+[['0','0']], 0),
              ([['1','1/2']]+[['1/3','1/4']]*4, 0),
              ([['0','1']]+[['0','1/2']]*3+[['0','0']], 0),
              ([['1/3'],['0'],['1'],['1/3'],['0']], 2),
              ([['1/2','0']]*3+[['0','0']]*2, 2)]
    cases += [([['0']]*n, n-1) for n in range(1, 6)]
    exact_trees = samples = 0
    for frequencies, root in cases:
        x = TwoProfileInstance(frequencies, root)
        n = len(frequencies)
        children = [c for c in range(n) if c != root]
        trees = []
        for choices in product(*([p for p in range(n) if p != c] for c in children)):
            parents = dict(zip(children, choices))
            if feasible(x.f, root, parents):
                trees.append(parents)
        assert x.count() == len(trees), (frequencies, x.count(), len(trees))
        for parents in trees:
            assert actual_choice_probability(x, parents) == Q(1, len(trees))
            exact_trees += 1
        for seed in range(5):
            parents = x.sample(Random(seed))
            assert feasible(x.f, root, parents) and x.validate(parents)
            samples += 1
    weighted_forests = sum(check_prufer_weights(q, z)
                           for q in range(1, 4) for z in range(1, 5))
    lah_cases = 0
    for b in range(1, 21):
        for d in range(1, b+1):
            assert lah_weights(b, d) == [factorial(b)*comb(b-1, ell-1)//factorial(ell)
                                        for ell in range(1, d+1)]
            lah_cases += 1
    # Label collapse loses one of the three feasible labelled trees here.
    assert TwoProfileInstance([['1'], ['1/2'], ['1/2']]).count() == 3
    # Unsupported label-dependent restrictions are not a silent API option.
    rejected = 0
    for frequencies, root in [([['1'],['1/2'],['1/3']],0),
                              ([['1'],['1/2']],1),
                              ([['1','0'],['0','1']],0)]:
        try:
            TwoProfileInstance(frequencies, root)
        except ValueError:
            rejected += 1
        else:
            raise AssertionError('Unsupported instance was accepted')
    large = TwoProfileInstance([['1']]*10000+[['1/3']]*10000+[['0']]*10000)
    count = large.count()
    assert large.validate(large.sample(Random(2026)))
    report = {'status':'passed', 'exhaustive_frequency_instances':len(cases),
              'exact_uniform_tree_probabilities':exact_trees,
              'independently_validated_samples':samples,
              'weighted_prufer_cases':12, 'exact_weighted_forest_probabilities':weighted_forests,
              'lah_recurrence_cases':lah_cases, 'unsupported_inputs_rejected':rejected,
              'table_free_example_vertices':30000, 'table_free_count_bits':count.bit_length(),
              'lean_compilation':'not_run',
              'formal_scope':'actual tree-chain-bundle and zero-graft equivalences; classical closed enumerations are outside Lean'}
    out = Path(__file__).with_name('two-profile-verification-results.json')
    out.write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps(report, indent=2))


if __name__ == '__main__':
    main()
