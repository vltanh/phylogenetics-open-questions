#!/usr/bin/env python3
"""Independent enumeration and exact outcome probabilities for the checkpoint."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import comb, factorial
from pathlib import Path
from random import Random
import json
from profile_sampler import ProfileInstance, TwoProfileInstance, two_profile_count


def outcome_probability(instance, parents):
    """Sum over interchangeable child orders symbolically, without sampling."""
    x = instance
    q, z = len(x.positive), len(x.zeros)
    if not q:
        return Q(1, x.count())
    children = {v: [] for v in x.positive}
    for v in x.positive:
        if v != x.root:
            children[parents[v]].append(v)

    def descendants(v):
        return [v] + [u for child in children[v] for u in descendants(child)]

    def sizes(vertices):
        c = Counter(x.typ[v] for v in vertices)
        return tuple(c[j] for j in range(x.k))

    def probability(root):
        i = x.typ[root]
        counts = sizes(descendants(root))
        last = root
        chain = [root]
        while True:
            same = [v for v in children[last] if x.typ[v] == i]
            if not same:
                break
            assert len(same) == 1 and len(children[last]) == 1
            last = same[0]
            chain.append(last)
        assert len(chain) == counts[i]
        branches = sorted(children[last], key=lambda v: (x.typ[v], v))
        c = sizes(branches)
        degree = tuple(0 if j == i else count for j, count in enumerate(counts))
        terms = [term for term in x.terms[i] if term[0] == c]
        assert len(terms) == 1
        _, poly, divisor = terms[0]
        result = poly[degree] / divisor / x.trees[i][counts]
        result /= factorial(counts[i]-1)
        suffix = [None]*(len(branches)+1)
        suffix[-1] = x.one
        for h in reversed(range(len(branches))):
            suffix[h] = x.mul(x.trees[x.typ[branches[h]]], suffix[h+1])
        for h, child in enumerate(branches):
            j = x.typ[child]
            allocation = sizes(descendants(child))
            rest = tuple(a-b for a, b in zip(degree, allocation))
            result *= x.trees[j][allocation] * suffix[h+1][rest] / suffix[h][degree]
            for total, taken in zip(degree, allocation):
                result /= comb(total, taken)
            result /= allocation[j]
            result *= probability(child)
            degree = rest
        for number in c:
            result *= factorial(number)
        return result

    result = probability(x.root)
    if z:
        result /= q*(q+z)**(z-1)
    return result


def main():
    cases = []
    for a in range(1, 4):
        for b in range(5):
            for z in range(3):
                if a+b+z <= 7:
                    cases.append(([['1']]*a+[['1/3']]*b+[['0']]*z, 0))
    cases += [([['1','1'],['1/2','0'],['1/2','0'],['0','1/2'],['0','1/2']],0),
              ([['1'],['1/2'],['1/2'],['1/4'],['1/4']],0),
              ([['1/3'],['0'],['1'],['1/3'],['0']],2),
              ([['0']]*5,3)]
    stats = {'exhaustive_instances': 0, 'exact_uniform_probabilities': 0,
             'valid_samples': 0, 'two_profile_formula_cases': 0, 'closed_form_sample_cases': 0}
    for f, root in cases:
        x = ProfileInstance(f, root)
        n = len(f)
        children = [c for c in range(n) if c != root]
        feasible = []
        for choices in product(*([p for p in range(n) if p != c] for c in children)):
            parents = dict(zip(children, choices))
            if x.validate(parents):
                feasible.append(parents)
        assert x.count() == len(feasible), (f, x.count(), len(feasible))
        for parents in feasible:
            assert outcome_probability(x, parents) == Q(1, len(feasible))
            stats['exact_uniform_probabilities'] += 1
        for seed in range(5):
            assert x.validate(x.sample(Random(seed)))
            stats['valid_samples'] += 1
        stats['exhaustive_instances'] += 1
    for a in range(1, 5):
        for b in range(1, 10):
            x = ProfileInstance([['1']]*a+[['1/3']]*b)
            assert x.count() == two_profile_count(a, b, 3)
            stats['two_profile_formula_cases'] += 1
            fast = TwoProfileInstance([['1']]*a+[['1/3']]*b)
            assert fast.count() == x.count()
            assert fast.validate(fast.sample(Random(2026)))
            stats['closed_form_sample_cases'] += 1
    large = ProfileInstance([['1']]*100+[['1/3']]*100+[['0']]*100)
    assert large.validate(large.sample(Random(2026)))
    stats['large_example_vertices'] = 300
    stats['large_example_count_digits'] = len(str(large.count()))
    scalable = TwoProfileInstance([['1']]*10000+[['1/3']]*10000+[['0']]*10000)
    scalable_count = scalable.count()
    assert scalable.validate(scalable.sample(Random(2026)))
    stats['table_free_example_vertices'] = 30000
    stats['table_free_example_count_bits'] = scalable_count.bit_length()
    result = {'status':'passed', 'scope':'research checkpoint; not integrated into Lean package',
              'counts':stats, 'lean_compilation':'not_run', 'lean_formalization':'not_yet_written'}
    out = Path(__file__).with_name('verification-results.json')
    out.write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
