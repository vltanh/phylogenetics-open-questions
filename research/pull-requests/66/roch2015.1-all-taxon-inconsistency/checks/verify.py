#!/usr/bin/env python3
"""Exact independent checks; Python standard library only.

The core check scores actual labelled trees with Sankoff's minimum-extension dynamic
program, independently of the compact Fitch distribution recurrence used by Lean.
It compares the resulting finite Ewens sum with exact polynomial integration.
Finite checks supplement, and do not replace, the uniform symbolic argument.
"""

from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import factorial
import argparse
import json
from pathlib import Path


def shapes(n):
    """All non-plane rooted binary shapes on n leaves; () is a leaf."""
    return _shapes(n)


@lru_cache(None)
def _shapes(n):
    if n == 1:
        return ((),)
    ans = set()
    for k in range(1, n):
        for a in _shapes(k):
            for b in _shapes(n-k):
                ans.add(tuple(sorted((a, b), key=repr)))
    return tuple(sorted(ans, key=repr))


def size(t):
    return 1 if not t else size(t[0]) + size(t[1])


def label(t, first):
    if not t:
        return first, first+1
    l, j = label(t[0], first)
    r, k = label(t[1], j)
    return (l, r), k


def sankoff(t, character):
    """Literal minimum extension conditional on each root state, not Fitch recursion."""
    if isinstance(t, int):
        return (0, 10**9) if character[t] == 0 else (10**9, 0)
    x, y = sankoff(t[0], character), sankoff(t[1], character)
    return tuple(min(x[b] + (a != b) for b in (0, 1)) +
                 min(y[b] + (a != b) for b in (0, 1)) for a in (0, 1))


def fitch(t, character):
    if isinstance(t, int):
        return 1 << character[t], 0
    a, x = fitch(t[0], character)
    b, y = fitch(t[1], character)
    return ((a & b), x+y) if a & b else ((a | b), x+y+1)


def merge(a, b):
    return ((a & b), 0) if a & b else ((a | b), 1)


def outer_cost(a, b, c, d):
    x, i = merge(a, b)
    y, j = merge(c, d)
    _, k = merge(x, y)
    return i+j+k


def trim(p):
    p = list(p)
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return tuple(p)


def add(*ps):
    z = [F(0)] * max(map(len, ps))
    for p in ps:
        for k, a in enumerate(p):
            z[k] += a
    return trim(z)


def scale(c, p):
    return trim([c*x for x in p])


def sub(p, q):
    return add(p, scale(-1, q))


def mul(p, q):
    z = [F(0)] * (len(p)+len(q)-1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            z[i+j] += a*b
    return trim(z)


def value(p, x):
    y = F(0)
    for a in reversed(p):
        y = y*x + a
    return y


def integral(p):
    return sum((a/F(i+1) for i, a in enumerate(p)), F(0))


P, Q = (F(0), F(1)), (F(1), F(-1))
ZERO, ONE = (F(0),), (F(1),)


@lru_cache(None)
def profile(t):
    if not t:
        return ONE, ONE, ZERO
    a, b, c = profile(t[0])
    x, y, z = profile(t[1])
    return (add(mul(Q, mul(a, x)), mul(a, z), mul(c, x)),
            add(mul(P, mul(b, y)), mul(b, z), mul(c, y)),
            add(mul(mul(P, Q), add(mul(a, y), mul(b, x))), mul(c, z)))


def gap_density(c, d):
    ac, bc, _ = profile(c)
    ad, bd, _ = profile(d)
    return scale(F(1, 2), mul(mul(P, Q), mul(sub(ac, bc), sub(ad, bd))))


def comb(n):
    t = ()
    for _ in range(n-1):
        t = ((), t)
    return t


def balanced(n):
    if n == 1:
        return ()
    return (balanced(n//2), balanced(n-n//2))


def check_nni_states():
    nonzero = []
    for a, b, c, d in product((1, 2, 3), repeat=4):
        diff = outer_cost(a, c, b, d) - outer_cost(a, b, c, d)
        expected = ((a == 1)*(d == 2)-(a == 2)*(d == 1)) * \
                   ((b == 1)*(c == 2)-(b == 2)*(c == 1))
        assert diff == expected, (a, b, c, d, diff, expected)
        if diff:
            nonzero.append([a, b, c, d, diff])
    assert len(nonzero) == 4
    return nonzero


def check_pair(c, d):
    lc, next_label = label(c, 2)
    ld, n = label(d, next_label)
    good = ((0, 1), (lc, ld))
    bad = ((0, lc), (1, ld))
    diff_by_k = Counter()
    characters = 0
    for character in product((0, 1), repeat=n):
        good_sc = min(sankoff(good, character))
        bad_sc = min(sankoff(bad, character))
        assert good_sc == fitch(good, character)[1]
        assert bad_sc == fitch(bad, character)[1]
        diff_by_k[sum(character)] += bad_sc-good_sc
        characters += 1
    # Both orientations occur, so divide the beta weight by two.
    ewens = sum((F(diff_by_k[k] * factorial(k-1) * factorial(n-k-1),
                       2 * factorial(n-1)) for k in range(1, n)), F(0))
    den = gap_density(c, d)
    assert integral(den) == ewens, (c, d, integral(den), ewens)
    if size(c) >= 2 and size(d) >= 2:
        assert ewens >= F(1, 60)
    else:
        assert ewens == 0
    for p in map(F, ('0', '1/5', '1/4', '2/5', '1/2', '3/5', '3/4', '4/5', '1')):
        q = 1-p
        exact = sum((v*p**k*q**(n-k) for k, v in diff_by_k.items()), F(0))
        assert exact == 2*p*q*value(den, p)
        assert exact >= 0
        if p not in (0, F(1, 2), 1) and size(c) >= 2 and size(d) >= 2:
            assert exact > 0
    return n, characters, ewens


def check_profiles(max_size=12):
    checks = 0
    for n in range(1, max_size+1):
        for t in shapes(n):
            a, b, c = profile(t)
            assert add(mul(Q, a), mul(P, b), c) == ONE
            for p in map(F, ('1/10', '1/4', '2/5', '1/2', '3/4')):
                q = 1-p
                av, bv, cv = value(a, p), value(b, p), value(c, p)
                assert av > 0 and bv > 0 and cv >= 0
                if p < q:
                    assert av >= bv
                    assert 2*p*q*(av-bv) - (q-p)*cv >= 0
                    if n >= 2:
                        assert av-bv >= q-p
                    if n >= 4:
                        assert av-bv > q-p
                checks += 1
    return checks


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--output', type=Path)
    args = ap.parse_args()
    states = check_nni_states()
    pairs = characters = 0
    small_gaps = {}
    # Every rooted shape pair whose TOTAL augmented tree has at most ten leaves.
    # Includes singleton cases to check the exact vanishing boundary.
    for i in range(1, 8):
        for j in range(i, 9-i):
            for c in shapes(i):
                for d in shapes(j):
                    n, num, gap = check_pair(c, d)
                    pairs += 1
                    characters += num
                    if i >= 2 and j >= 2:
                        small_gaps.setdefault(n, set()).add(str(gap))
    profile_checks = check_profiles()
    large = []
    for n in (12, 20, 32, 50, 64):
        for kind, d in (('comb', comb(n-4)), ('balanced', balanced(n-4))):
            gamma = integral(gap_density(((), ()), d))
            assert gamma >= F(1, 60)
            large.append({'n': n, 'shape': kind, 'gap': str(gamma)})
    report = {
        'status': 'pass',
        'method': 'exact Fraction arithmetic; independent Sankoff minimum-extension scores',
        'root_state_cases': 81,
        'nonzero_nni_cases': states,
        'shape_pairs': pairs,
        'characters_scored_on_two_trees': characters,
        'profile_parameter_cases': profile_checks,
        'exact_small_gaps': {str(n): sorted(v) for n, v in sorted(small_gaps.items())},
        'large_shape_checks': large,
        'formal_status': 'Lean source draft; not compiled or kernel checked',
    }
    if args.output:
        args.output.write_text(json.dumps(report, indent=2) + '\n')
    print(f'PASS: 81 NNI state cases; {pairs} shape pairs; {characters} binary characters; '
          f'{profile_checks} profile cases; {len(large)} larger exact integrals.')
    print('Six-taxon coefficient:', sorted(small_gaps[6]))


if __name__ == '__main__':
    main()
