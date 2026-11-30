#!/usr/bin/env python3
"""Exact finite-model checks independent of the Lean proof scripts.

No Lean compiler is invoked. These exhaustive checks support, but do not replace,
the all-length mathematical proof.
"""
from fractions import Fraction as F
from itertools import product
import math
import sys

sys.dont_write_bytecode = True
from reverse_alignment import homology, profile, reverse, rows


def kernel(rho, alpha, kappa, r):
    beta = rho * (1 - alpha) * kappa
    ordinary = dict(M=(1-beta)*rho*alpha, I=beta,
                    D=(1-beta)*rho*(1-alpha), E=(1-beta)*(1-rho))
    deleted = dict(M=kappa*rho*alpha, I=1-kappa,
                   D=kappa*rho*(1-alpha), E=kappa*(1-rho))
    base = dict(M=ordinary, I=ordinary, D=deleted)
    lifted = {s: {t: (r if s == t else 0)+(1-r)*base[s][t] for t in 'MID'} |
                 {'E': (1-r)*base[s]['E']} for s in 'MID'}
    return ordinary, base, lifted


def weight(w, start, step):
    if not w:
        return start['E']
    ans = start[w[0]]
    for a, b in zip(w, w[1:]):
        ans *= step[a][b]
    return ans * step[w[-1]]['E']


def reverse_profile(w):
    swap = {'I': 'D', 'D': 'I'}
    return 'M'.join(''.join(swap[s] for s in gap[::-1]) for gap in w.split('M'))


def marginal_by_fragmentations(w, start, base, r):
    """Enumerate actual consecutive fragments, not lifted transition factors."""
    if not w:
        return start['E']
    total = F(0)
    for cuts in product((False, True), repeat=len(w)-1):
        fragments = []
        begin = 0
        for i, cut in enumerate(cuts, 1):
            if cut:
                fragments.append(w[begin:i])
                begin = i
        fragments.append(w[begin:])
        if any(len(set(fragment)) != 1 for fragment in fragments):
            continue
        fragment_path = ''.join(fragment[0] for fragment in fragments)
        term = weight(fragment_path, start, base)
        for fragment in fragments:
            term *= (1-r)*r**(len(fragment)-1)
        total += term
    return total


def joint(columns, start, step, pi, transition):
    ans = weight(profile(columns), start, step)
    for a, b in columns:
        if a is None:
            ans *= pi[b]
        elif b is None:
            ans *= pi[a]
        else:
            ans *= pi[a]*transition[a][b]
    return ans


def main():
    # These are physical TKF rates lambda=1, mu=2, t=log(2), with exact exponentials.
    params = F(1, 2), F(1, 4), F(8, 9), F(1, 2)
    start, base, lifted = kernel(*params)
    assert all(sum(row.values()) == 1 for row in [start, *base.values(), *lifted.values()])
    assert weight('ID', start, lifted) == F(1, 108)
    assert weight('DI', start, lifted) == F(1, 432)
    profile_count = 0
    for n in range(10):
        for letters in product('MID', repeat=n):
            w = ''.join(letters)
            rw = reverse_profile(w)
            assert reverse_profile(rw) == w
            assert weight(rw, start, lifted) == weight(w, start, lifted)
            profile_count += 1

    fragment_count = 0
    for r in [F(0), F(1, 2), F(4, 5)]:
        start, base, lifted = kernel(*params[:3], r)
        for n in range(7):
            for letters in product('MID', repeat=n):
                w = ''.join(letters)
                assert marginal_by_fragmentations(w, start, base, r) == weight(w, start, lifted)
                fragment_count += 1

    start, base, lifted = kernel(*params)
    pi = {0: F(1, 3), 1: F(2, 3)}
    transition = {0: {0: F(1, 2), 1: F(1, 2)},
                  1: {0: F(1, 4), 1: F(3, 4)}}
    alphabet = [(a, b) for a in [None, 0, 1] for b in [None, 0, 1]
                if a is not None or b is not None]
    decorated_count = 0
    for n in range(6):
        for columns_tuple in product(alphabet, repeat=n):
            columns = list(columns_tuple)
            reversed_columns = reverse(columns)
            assert reverse(reversed_columns) == columns
            x, y = rows(columns)
            assert rows(reversed_columns) == (y, x)
            assert homology(reversed_columns) == [(j, i) for i, j in homology(columns)]
            assert profile(reversed_columns) == reverse_profile(profile(columns))
            assert joint(reversed_columns, start, lifted, pi, transition) == \
                joint(columns, start, lifted, pi, transition)
            decorated_count += 1

    # Continuous-time parameters, including zero time; separate from rational algebra checks.
    physical_count = 0
    for lam, mu, t, r in product([0.2, 1.0], [1.2, 3.0], [0, 0.1, 1, 5], [0, 0.3, 0.9]):
        a = math.exp(-mu*t)
        b = lam*(-math.expm1(-(mu-lam)*t))/(mu-lam*math.exp(-(mu-lam)*t))
        k = 1.0 if t == 0 else mu*b/(lam*(-math.expm1(-mu*t)))
        assert abs(b-(lam/mu)*(1-a)*k) < 2e-14
        st, _, tr = kernel(lam/mu, a, k, r)
        assert min(v for row in [st, *tr.values()] for v in row.values()) >= -2e-14
        assert all(abs(sum(row.values())-1) < 2e-14 for row in [st, *tr.values()])
        for w in ['ID', 'IID', 'DDIIMIDIDMIII', 'M', '', 'DDDMIIII']:
            assert math.isclose(weight(w, st, tr), weight(reverse_profile(w), st, tr),
                                rel_tol=1e-11, abs_tol=1e-14)
        physical_count += 1

    print(f'Passed {profile_count} exact profile/involution checks; '
          f'{fragment_count} independent hidden-fragment sums; '
          f'{decorated_count} exact emitted-alignment, row-order and homology checks; '
          f'{physical_count} continuous-time parameter checks.')
    print('Plain row swap counterexample: P(ID)=1/108, P(DI)=1/432. Lean was not run.')


if __name__ == '__main__':
    main()
