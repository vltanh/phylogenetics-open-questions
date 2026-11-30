#!/usr/bin/env python3
"""Independent exact checks; logarithmic inequalities use rational enclosures.

These tests supplement the proof; they are not a Lean/kernel check.
"""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from pathlib import Path
import json
import random

RNG = random.Random(20261130)
COUNTS = {}


def count(name):
    COUNTS[name] = COUNTS.get(name, 0) + 1


def spread(x):
    return max(x) - min(x)


def tropical(u, v):
    return spread([x-y for x, y in zip(u, v)])


def ratio_span(p, q):
    ratios = [x/y for x, y in zip(p, q)]
    return max(ratios)/min(ratios)


def small_log_bounds(x, n=85):
    """For 1<=x<=2, sum atanh series and bound its positive tail."""
    assert 1 <= x <= 2
    z = (x-1)/(x+1)
    partial = sum((2*z**(2*j+1)/F(2*j+1) for j in range(n)), F(0))
    tail = 2*z**(2*n+1)/(F(2*n+1)*(1-z*z))
    return partial, partial+tail


LOG2 = small_log_bounds(F(2))


@lru_cache(maxsize=None)
def log_bounds(x):
    assert x > 0
    if x < 1:
        lo, hi = log_bounds(1/x)
        return -hi, -lo
    k = 0
    y = x
    while y > 2:
        y /= 2
        k += 1
    lo, hi = small_log_bounds(y)
    return lo+k*LOG2[0], hi+k*LOG2[1]


def mass(weights, rates, exp_time):
    return sum((w*exp_time**(-r) for w, r in zip(weights, rates)), F(0))


def effective(weights, rates, exp_time):
    terms = [w*exp_time**(-r) for w, r in zip(weights, rates)]
    return sum(r*x for r, x in zip(rates, terms))/sum(terms)


def ultrametric_exponents(n=4, root=6):
    clusters = [{i} for i in range(n)]
    d = [[0]*n for _ in range(n)]
    times = sorted(RNG.sample(range(1, root), n-2)) + [root]
    for time in times:
        a, b = sorted(RNG.sample(range(len(clusters)), 2), reverse=True)
        A, B = clusters.pop(a), clusters.pop(b)
        for i in A:
            for j in B:
                d[i][j] = d[j][i] = time
        clusters.append(A | B)
    for i, j, k in combinations(range(n), 3):
        vals = sorted([d[i][j], d[i][k], d[j][k]])
        assert vals[1] == vals[2]
    return [F(d[i][j]) for i, j in combinations(range(n), 2)]


def generic_geometry():
    def g(x):
        return 3*x if x <= 1 else 3+(x-1)/3
    for _ in range(2000):
        u = [F(RNG.randrange(31), 10) for _ in range(8)] + [F(3)]
        v = [F(3)] + [F(RNG.randrange(31), 10) for _ in range(8)]
        before = tropical(u, v)
        after = tropical(list(map(g, u)), list(map(g, v)))
        assert before/3 <= after <= 3*before
        count('exact_generic_common_diameter_calibrations')
    for s, t in [(F(1, 3), F(2, 3)), (F(2), F(5, 2))]:
        u, v = [s, F(3), F(3)], [t, F(3), F(3)]
        slope = (g(t)-g(s))/(t-s)
        assert tropical(list(map(g, u)), list(map(g, v))) == slope*tropical(u, v)
        count('exact_sharp_three_taxon_secants')


def mixture_checks():
    models = [([F(1, 2), F(1, 2)], [0, 1]),
              ([F(1, 3), F(2, 3)], [1, 3]),
              ([F(1, 6), F(1, 3), F(1, 2)], [0, 1, 2]),
              ([F(1)], [2])]
    trees = [ultrametric_exponents() for _ in range(22)]
    for weights, rates in models:
        previous = None
        for t in range(15):
            q = F(2)**t
            terms = [w*q**(-r) for w, r in zip(weights, rates)]
            total = sum(terms)
            theta = effective(weights, rates, q)
            variance = sum(x*(r-theta)**2 for r, x in zip(rates, terms))/total
            m2 = sum(x*r*r for r, x in zip(rates, terms))/total
            assert variance == m2-theta*theta
            assert min(rates) <= theta
            assert variance >= 0
            assert (variance == 0) == (len(set(rates)) == 1)
            if previous is not None:
                assert theta <= previous
                assert (theta == previous) == (len(set(rates)) == 1)
            previous = theta
            count('exact_posterior_variance_and_monotonicity_checks')
        assert effective(weights, rates, F(2)**64)-min(rates) < F(1, 10**12)
        count('minimum_rate_limit_checks')
        a = effective(weights, rates, F(2)**6)
        b = effective(weights, rates, F(2))
        for u, v in combinations(trees, 2):
            d = tropical(u, v)
            p = [mass(weights, rates, F(2)**int(t)) for t in u]
            q = [mass(weights, rates, F(2)**int(t)) for t in v]
            ratio = ratio_span(p, q)
            if d == 0:
                assert ratio == 1
            elif len(set(rates)) == 1:
                assert ratio == F(2)**(rates[0]*int(d))
            else:
                lo, hi = log_bounds(ratio)
                assert a*d*LOG2[1] < lo
                assert hi < b*d*LOG2[0]
            count('certified_mixture_tree_calibrations')
        if len(set(rates)) > 1:
            for s, t, shift in [(1, 2, 1), (2, 5, 2), (4, 6, 3)]:
                u = [F(2)**s, F(2)**t, F(2)**t]
                v = [x*F(2)**shift for x in u]
                assert ratio_span(u, v) == 1
                assert ratio_span([mass(weights, rates, x) for x in u],
                                  [mass(weights, rates, x) for x in v]) > 1
                count('exact_positive_shift_obstructions')


def explicit_obstructions():
    f = lambda x: (1+1/x)/2
    u, v = [F(2), F(4), F(4)], [F(20, 7), F(8), F(8)]
    assert ratio_span(u, v) == F(7, 5)
    assert ratio_span(list(map(f, u)), list(map(f, v))) == 1
    count('exact_uncalibrated_collapse')
    f2 = lambda x: (1/x+1/(x*x))/2
    v = [2*x for x in u]
    assert ratio_span(u, v) == 1
    assert ratio_span(list(map(f2, u)), list(map(f2, v))) == F(27, 25)
    count('exact_positive_minimum_rate_shift_failure')
    for alpha in [F(1, 3), F(1), F(5, 2), F(7)]:
        for eps in [F(1, 2), F(1, 10), F(1, 100), F(1, 1000)]:
            T = alpha/eps+1
            ratio = (alpha+T+1)/(alpha+T)
            lo, hi = log_bounds(ratio)
            assert 0 < lo and alpha*hi < eps
            assert alpha/(alpha+T) < eps
            # u=(T,T+2,T+2), v=(T+1,T+2,T+2): both positive ultrametrics.
            assert tropical([T, T+2, T+2], [T+1, T+2, T+2]) == 1
            count('certified_gamma_positive_saturation_witnesses')


def noise_checks():
    for _ in range(1500):
        delta = F(RNG.randrange(1, 50), 100)
        p = [F(RNG.randrange(1, 21), 20) for _ in range(6)]
        q = [F(RNG.randrange(1, 21), 20) for _ in range(6)]
        factors = lambda: [1+delta*F(RNG.randrange(-10, 11), 10) for _ in range(6)]
        ph = [x*y for x, y in zip(p, factors())]
        qh = [x*y for x, y in zip(q, factors())]
        ratio = ratio_span(ph, qh)/ratio_span(p, q)
        K = (1+delta)/(1-delta)
        assert K**(-2) <= ratio <= K**2
        count('exact_relative_noise_bounds')
    for delta in [F(1, 100), F(1, 10), F(1, 2), F(9, 10)]:
        ph, qh = [1+delta, 1-delta, 1-delta], [1-delta, 1+delta, 1+delta]
        K = (1+delta)/(1-delta)
        assert ratio_span(ph, qh) == K*K
        count('exact_noise_constant_sharpness_witnesses')


if __name__ == '__main__':
    generic_geometry()
    mixture_checks()
    explicit_obstructions()
    noise_checks()
    result = {
        'status': 'PASS', 'arithmetic': 'Fraction exact; logarithms enclosed by rational atanh-series bounds',
        'seed': 20261130, 'counts': COUNTS,
        'lean_compilation': 'NOT RUN', 'kernel_verification': 'NOT CLAIMED'
    }
    Path(__file__).with_name('results.json').write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps(result, indent=2))
