#!/usr/bin/env python3
"""Independent rational checks of normalization, profiles, coupling and error control."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from math import factorial

from network_fit import (evaluate, likelihood, universal, ray_envelope,
                         tree_envelope, saturated_envelope)


def polya_word(word):
    c = [0, 0, 0]
    ans = F(1)
    for j in word:
        ans *= F(c[j] + 1, sum(c) + 3)
        c[j] += 1
    return ans


def counts(word):
    return tuple(word.count(j) for j in range(3))


def paths(n, atoms):
    """Joint whole-locus law; each atom is (quartet-coordinate vector, probability)."""
    for choices in product(atoms, repeat=n):
        mass = F(1)
        m = len(atoms[0][0])
        words = [[] for _ in range(m)]
        for outcome, prob in choices:
            mass *= prob
            for q, j in enumerate(outcome):
                words[q].append(j)
        yield mass, [counts(w) for w in words]


def main():
    counters = Counter()
    for n in range(8):
        total = F(0)
        for word in product(range(3), repeat=n):
            assert polya_word(word) == universal(counts(list(word)))
            total += polya_word(word)
            counters["exact_ordered_words"] += 1
        assert total == 1
    for n in range(16):
        for a in range(n + 1):
            for b in range(n - a + 1):
                c = (a, b, n - a - b)
                u, _ = tree_envelope(c)
                assert u > 0
                for j in range(3):
                    uj, fit = ray_envelope(c, j)
                    for z in range(21):
                        s = F(1, 3) + F(z, 30)
                        p = [(1-s)/2] * 3
                        p[j] = s
                        assert likelihood(c, p) <= uj <= u
                        counters["ray_domination_cases"] += 1
                assert universal(c) <= saturated_envelope(c)
    # Shared gene trees may make two quartet coordinates perfectly dependent,
    # anticorrelated by category permutation, or partly dependent.
    laws = [
        [((0,0),F(2,3)),((1,1),F(1,6)),((2,2),F(1,6))],
        [((0,2),F(2,3)),((1,1),F(1,6)),((2,0),F(1,6))],
        [((0,0),F(1,3)),((0,1),F(1,6)),((1,0),F(1,6)),
         ((1,2),F(1,6)),((2,1),F(1,6))],
        [((i,j),F(1,9)) for i in range(3) for j in range(3)],
    ]
    for law in laws:
        p = [[sum(m for y,m in law if y[q]==j) for j in range(3)] for q in range(2)]
        for n in range(1,5):
            mean = F(0)
            rejected = {alpha:F(0) for alpha in (F(1,2),F(1,5),F(1,20))}
            for mass, cc in paths(n, law):
                e = sum(universal(c)/likelihood(c, pp) for c, pp in zip(cc,p))/2
                mean += mass * e
                for alpha in rejected:
                    if e >= 1/alpha:
                        rejected[alpha] += mass
                counters["dependent_locus_paths"] += 1
            assert mean == 1
            for alpha, mass in rejected.items():
                assert mass <= alpha
                counters["nonzero_rejection_tests"] += mass > 0
                counters["markov_tests"] += 1
    # Nonvacuous deep exact tests: count vectors suffice under perfect dependence.
    for n in (15,30,60):
        p = (F(2,3),F(1,6),F(1,6))
        rejected = F(0)
        for a in range(n+1):
            for b in range(n-a+1):
                c = (a,b,n-a-b)
                multinomial = factorial(n)//(factorial(c[0])*factorial(c[1])*factorial(c[2]))
                e = universal(c)/likelihood(c,p)
                if e >= 20:
                    rejected += multinomial*likelihood(c,p)
        assert 0 < rejected <= F(1,20)
        counters["deep_nonzero_size_tests"] += 1
    # Exact finite composite null: marginal vectors differ but truth is in the list.
    models = [((F(2,3),F(1,6),F(1,6)),)*2,
              ((F(1,3),)*3,)*2]
    for truth in models:
        law = [((j,j),truth[0][j]) for j in range(3)]
        prob = F(0)
        for mass, cc in paths(5,law):
            scores=[sum(universal(c)/likelihood(c,p) for c,p in zip(cc,model))/2 for model in models]
            e = min(scores)
            relaxation = sum(universal(c)/max(likelihood(c,model[q]) for model in models)
                             for q,c in enumerate(cc))/2
            assert relaxation <= e
            if e >= 5: prob += mass
            counters["composite_paths"] += 1
        assert prob <= F(1,5)
    # Arbitrary dependent multiplication is not safe.
    for r in (F(1,2),F(1,5),F(1,20)):
        assert r*(1/r) == 1
        assert r*(1/r)**2 == 1/r > 1
    for m in (F(1),F(2),F(10),F(1000)):
        assert min((1+m)/2,(m+1)/2) == (1+m)/2
        assert (min(1,m)+min(m,1))/2 == 1
    fixture={"mode":"tree_rays","alpha":"1/20", "rows":[
        {"name":"ABCD","counts":[90,55,5]},
        {"name":"ABCE","counts":[90,55,5]}]}
    assert evaluate(fixture)["reject"] is True
    fixture["mode"]="saturated"
    assert evaluate(fixture)["reject"] is False
    bad={"mode":"finite_models","rows":[{"name":"q","counts":[1,0,0]}],
         "models":[{"name":"zero","cfs":{"q":[1,0,0]}}]}
    try:
        evaluate(bad)
        raise AssertionError("zero CF accepted")
    except ValueError:
        pass
    print(dict(sorted(counters.items())))
    print("PASS: exact checks; Lean compilation was not performed.")


if __name__ == "__main__":
    main()
