#!/usr/bin/env python3
"""Independent exact checks for the new recurrence and actual observation experiments.

Rational identities are exact. Checks involving exp/sqrt are separately labelled
floating-point sanity checks; none substitutes for the uncompiled all-size proof.
"""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from math import comb, exp, log, sqrt
import json


def binomial(n, r):
    return F(comb(n, r), 2**n)


def radius(n, r):
    return max(r, n-r)-n//2


def law(trials, baseline):
    result = defaultdict(F)
    for z in product(*(range(n+1) for n in trials)):
        weight = F(1)
        for n, r in zip(trials, z):
            weight *= binomial(n, r)
        y = tuple(b+r for b, r in zip(baseline, z))
        assert y not in result, 'shift map must be injective'
        result[y] += weight
    assert sum(result.values()) == 1
    return result


def check_recurrence():
    modes = products = reflected = 0
    for m in range(257):
        p, q = binomial(2*m, m), binomial(2*m+2, m+1)
        assert (2*m+2)*q == (2*m+1)*p
        assert (4*m+1)*p*p >= 1
        assert (2*m+1)**2*(4*m+5)-(2*m+2)**2*(4*m+1) == 1
        assert binomial(2*m+1, m) == q
        modes += 1
    for n in range(1, 257):
        h = n//2
        mode = binomial(n, h)
        assert 4*(n+1)*mode*mode >= 1
        for s in range(n//8+1):
            ratio_lower = F(1)
            for j in range(1, s+1):
                ratio_lower *= 1-F(4*j, n)
            assert mode*ratio_lower <= binomial(n, h+s)
            products += 1
        for r in range(n+1):
            d = radius(n, r)
            assert binomial(n, r) == binomial(n, h+d)
            reflected += 1
    return {'exact_even_invariants': modes, 'exact_ratio_products': products,
            'exact_reflections': reflected}


def check_exp_bounds():
    local = windows = 0
    for n in range(1, 257):
        for r in range(n+1):
            d = radius(n, r)
            if 8*d <= n:
                log_bound = -4*d*(d+1)/n-log(2)-log(n+1)/2
                log_mass = log(comb(n, r))-n*log(2)
                assert log_bound <= log_mass+1e-11
                local += 1
    for C in [0, F(1, 4), F(1, 2), 1, 2, 3]:
        threshold = 64*(C+1)**2
        for n in range(max(1, int(threshold)), max(1, int(threshold))+65):
            if n < threshold:
                continue
            lo = max(0, int(n/2-float(C)*sqrt(n))-1)
            hi = min(n, int(n/2+float(C)*sqrt(n))+1)
            for r in range(lo, hi+1):
                if abs(r-n/2) > float(C)*sqrt(n):
                    continue
                d = radius(n, r)
                assert 8*d <= n
                assert F(4*d*(d+1), n) <= 16*(C+1)**2
                log_bound = -16*float(C+1)**2-log(6)-log(n)/2
                assert log_bound <= log(comb(n, r))-n*log(2)+1e-10
                windows += 1
    return {'floating_local_bound_checks': local, 'floating_paper_window_checks': windows}


def check_pushforwards():
    experiments = outcomes = 0
    for dimension in range(1, 4):
        for trials in product(range(5), repeat=dimension):
            b = tuple(-3+2*j for j in range(dimension))
            q = law(trials, b)
            outcomes += len(q)
            for y, weight in q.items():
                expected = F(1)
                for n, yy, bb in zip(trials, y, b):
                    expected *= binomial(n, yy-bb)
                assert weight == expected
            experiments += 1
    laws = []
    box = list(product(range(-1, 2), repeat=2))
    for candidate in range(2):
        P = defaultdict(F)
        conditional = []
        for state in range(4):
            n = (16+8*(state % 3), 16+8*((state+candidate+1) % 3))
            shifts = ((state+candidate) % 3-1, (2*state+candidate) % 3-1)
            b = tuple(-nn//2+shift for nn, shift in zip(n, shifts))
            q = law(n, b)
            conditional.append((n, b, q))
            for y, w in q.items():
                P[y] += w/4
        assert sum(P.values()) == 1
        # U={0,1,2}, V={1,2,3}; the intersection has exact mass 1/2.
        for y in box:
            lower_coordinate = F(1)
            for state in [1, 2]:
                n, b, q = conditional[state]
                for nn, yy, bb in zip(n, y, b):
                    r = yy-bb
                    d = radius(nn, r)
                    assert 0 < nn <= 32 and 0 <= r <= nn and 8*d <= nn
                    assert F(4*d*(d+1), nn) <= 2
                    lower_coordinate = min(lower_coordinate, binomial(nn, r))
            assert P[y] >= lower_coordinate**2/2
        laws.append(P)
    overlap = sum(min(laws[0][y], laws[1][y]) for y in box)
    assert overlap > 0
    assert float(overlap) >= len(box)*(exp(-2)/(2*sqrt(33)))**2/2
    # A countable geometric history with alternating conditional laws has exact
    # parity weights 2/3 and 1/3; the remaining tail is exactly 2^(-cutoff).
    q0, q1 = law((2,), (-1,)), law((4,), (-2,))
    closed = {y: F(2, 3)*q0.get(y, 0)+F(1, 3)*q1.get(y, 0)
              for y in set(q0) | set(q1)}
    assert sum(closed.values()) == 1
    for cutoff in range(1, 65):
        partial = defaultdict(F)
        for x in range(cutoff):
            q = q0 if x % 2 == 0 else q1
            for y, w in q.items():
                partial[y] += F(1, 2**(x+1))*w
        assert sum(partial.values()) == 1-F(1, 2**cutoff)
        assert all(0 <= closed[y]-partial[y] <= F(1, 2**cutoff) for y in closed)
    return {'exact_pushforward_experiments': experiments, 'exact_outcome_masses': outcomes,
            'exact_mixture_candidates': 2, 'exact_common_box_points': len(box),
            'exact_geometric_history_tail_checks': 64}


if __name__ == '__main__':
    print(json.dumps({'status': 'PASS', 'checks': {**check_recurrence(), **check_exp_bounds(),
          **check_pushforwards()}, 'lean_compiled': False}, indent=2))
