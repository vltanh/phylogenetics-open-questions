#!/usr/bin/env python3
"""Independent exact counterexample checks; no Lean execution or CTMC truncation.

Graph cuts come from the separate graph-based checker, whereas the Lean
enumeration uses descendant multisets. All probabilities here are Fractions.
The enormous ancestral populations in the example are handled analytically.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import factorial
import json

from verify import graph_splits, project, canon


def coalescent(forest):
    if len(forest) == 1:
        yield forest[0]
        return
    for i, j in combinations(range(len(forest)), 2):
        rest = tuple(t for k, t in enumerate(forest) if k not in (i, j))
        yield from coalescent(rest + ((forest[i], forest[j]),))


def pgf(a, x):
    return a*x/(1-(1-a)*x)


def parameters(C):
    a, s, g = F(1, C**5), F(1, C**6), F(1, C**7)
    u = 6*s*(1-s)**5
    v = 1-(1-s)**6-u
    D = a+(1-a)*u
    t, r = u/D, (1-a)*u/D
    assert F(4, C) <= t <= F(6, C)
    assert F(2, C) <= r <= F(6, C)
    defect = 1-(1-g)*pgf(a, 1-v)
    assert 0 <= defect <= 15*s*s/a+g == F(16, C**7)
    ideal = t*(1-r)*r**5/972-t*r**6
    actual = ideal-2*defect
    conservative = ideal-F(32, C**7)
    explicit = F(128*(C-5838)-31104, 972*C**7)
    assert actual >= conservative >= explicit > 0
    q = t*r**3+defect
    q_bound = F(1296, C**4)+F(16, C**7)
    conditional_q = F(324, C**3)+F(4, C**6)
    assert q <= q_bound
    assert q/t <= q_bound/F(4, C) == conditional_q
    witness = a*(1-a)**5*s**6*(1-s)**30*g*F(2, 2700)
    assert witness > 0
    return dict(C=C, ideal_gap_lower=float(ideal),
                exact_defect_probability=float(defect),
                actual_gap_lower=float(actual),
                conservative_actual_gap_lower=float(conservative),
                explicit_positive_lower=float(explicit),
                explicit_fraction=str(explicit),
                retained_adverse_upper=str(conditional_q),
                rival_witness_lower=float(witness))


def main():
    S6 = (0, (1, (2, (3, (4, 5)))))
    B6 = (0, (1, ((2, 3), (4, 5))))
    ss, bs = graph_splits((6, S6)), graph_splits((6, B6))
    assert len(ss-bs) == len(bs-ss) == 1
    restrictions = partial = 0
    for m in range(8):
        for R in map(frozenset, combinations(range(7), m)):
            a, b = project(ss, R), project(bs, R)
            assert len(a-b) == len(b-a) <= 1
            restrictions += 1
            if R <= frozenset(range(6)) and m <= 5:
                assert len(a) == len(b)
                assert all(any(len(side) == 2 for side in split) for split in a | b)
                partial += 1
    counts = Counter()
    n = 0
    for tree in coalescent(tuple(range(6))):
        n += 1
        h = graph_splits(tree)
        counts['split2'] += canon((2, 3), (0, 1, 4, 5)) in h
        counts['split3'] += canon((3, 4, 5), (0, 1, 2)) in h
        h7 = graph_splits((6, tree))
        counts['rooted2'] += canon((2, 3), (0, 1, 4, 5, 6)) in h7
        counts['rooted3'] += canon((3, 4, 5), (0, 1, 2, 6)) in h7
        counts['complete_rival'] += h7 == bs
    assert n == 2700
    assert counts == dict(split2=396, split3=216, rooted2=360,
                          rooted3=135, complete_rival=2)
    assert F(factorial(6), 6**6)*F(396-216, 2700) == F(1, 972)
    assert F(factorial(6), 6**6)*F(360-135, 2700) == F(5, 3888)
    binomial_checks = 0
    for s in (F(1, 100), F(1, 30), F(1, 3), F(1)):
        masses = [F(0)]*7
        for k in range(7):
            for _ in combinations(range(6), k):
                masses[k] += s**k*(1-s)**(6-k)
        assert sum(masses) == 1
        assert masses[1] == 6*s*(1-s)**5
        assert sum(masses[2:]) == 1-(1-s)**6-6*s*(1-s)**5 <= 15*s*s
        binomial_checks += 1
    pgf_checks = 0
    for a in (F(1, 100), F(1, 2), F(1)):
        for u in (F(1, 1000), F(1, 3), F(1)):
            D = a+(1-a)*u
            t, r = u/D, (1-a)*u/D
            p0 = a*(1-u)/D
            assert p0+t == 1 and 0 <= r < 1
            assert sum(t*(1-r)*r**k for k in range(8))+t*r**8 == t
            for z in (F(0), F(1, 7), F(1, 2), F(1)):
                assert pgf(a, 1-u+u*z) == p0+t*(1-r)*z/(1-r*z)
                pgf_checks += 1
    result = dict(status='pass', ranked_histories=n, counts=dict(counts),
                  all_restrictions=restrictions, partial_histograms=partial,
                  binomial_models=binomial_checks, exact_pgf_checks=pgf_checks,
                  parameters=[parameters(C) for C in (10000, 20000, 1000000)],
                  lean_verification_record="checks/build-repair-verification.json", model_scope='branch-dependent IID birth-death',
                  conjecture_status='Partial',
                  claimed_result='No absolute positive adverse-probability threshold')
    print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
