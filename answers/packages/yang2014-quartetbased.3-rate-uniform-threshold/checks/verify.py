#!/usr/bin/env python3
"""Cross-check polynomial, site-pattern and extension calculations."""
from fractions import Fraction as F
from itertools import combinations, product
from calculator import jc_law, summarize, equal_formulas, balanced_formulas, report
from phases import events, value, roots, covers, strictly_positive, uniform
from extend import evaluate


def geometry():
    for t in ((1, 2, 3, 4, 1), (1, 3, 4, 2, 1), (1, 3, 4, 2, 2),
              (1, 3, 4, 2, 3), (1, 1, 5, 5, 1), (3, 3, 3, 3, 1)):
        polys, r = events(t)
        for z in (F(0), F(1, 2), F(2, 3), F(1)):
            x = [z**i for i in t]
            law = jc_law(x[:4], x[4])
            q, d, mean, choices = summarize(law)
            def scaled(p):
                return F(value(p, z), 4096)
            assert [scaled(p) for p in polys] == q
            assert [sorted(map(scaled, row)) for row in r] == list(map(sorted, choices))
            full, ds, m = evaluate(law)
            assert [full[frozenset((0, i))] for i in (1, 2, 3)] == q
            assert (ds, m) == (d, mean)
            if t[0] == t[1]:
                p, f, b, left, right = balanced_formulas(x[0], x[2], x[4])
                assert [p, f, f] == q and b == mean
                assert d == [min(left)]*2 + [min(right)]*2
            if t[0] == t[2]:
                assert equal_formulas(x[0], x[4]) == (q[0], q[1], mean)
            if t == (1, 3, 4, 2, 1) and z == F(1, 2):
                assert [w*65536 for w in q+[mean/3]] == [3423, 2835, 3267, 2987]
    law = jc_law([F(1, 10), F(9, 10)]*2, F(1, 2))
    assert summarize(law)[0][:2] == [F(27501, 640000), F(54129, 640000)]
    assert not report({(0, 0, 0, 0): F(1)})['single_split_intervals']


def signs():
    assert roots((0, -1, 5, -8, 4)) == 1   # z(z-1)(2z-1)^2
    assert strictly_positive((0, 1, -1))
    assert not strictly_positive((1, -4, 4))
    assert not strictly_positive(())
    assert covers([(-1, 2), (1, -2)])
    assert covers([(-1, 2), (1, -1, -2)])
    assert covers([(), (-1,)])
    assert not covers([(-2, 3), (1, -3)])
    assert not covers([(-1, 4, -4)])
    assert covers([(1, -4, 4)])
    assert covers([(9, -60, 100), (-1,)])
    assert uniform((1, 2, 3, 4, 1))
    assert [uniform((1, 3, 4, 2, s)) for s in (1, 2, 3)] == [False, False, True]
    for a, b, s in product(range(1, 8), range(1, 8), range(1, 4)):
        assert uniform((a, a, b, b, s)) == (6*s >= a+b)


def extension():
    law = {(0, 0, 1, 2, 1): F(1, 2), (0, 0, 1, 2, 2): F(1, 2)}
    split = frozenset((0, 1))
    for m, expected in zip('ASM', [F(1, 3), F(1, 4), F(1, 2)]):
        assert evaluate(law, m)[0][split] == expected
        assert split not in evaluate(law, m, True)[0]
        if m == 'A':
            assert evaluate(law, m)[2] == F(-7,30)
        # Swapping the ordered pair permutes the six extension inputs.
        for alt in ((0,1,0,0,1), (0,1,0,2,1)):
            other = {(0,0,1,1,2): F(1,2), alt: F(1,2)}
            flip = {(s[1],s[0],*s[2:]): w for s,w in other.items()}
            assert evaluate(other,m)[0][split] == evaluate(flip,m)[0][split]
    k = F(3, 64)
    # Sum the saturated law by equality pattern, with taxon 0 fixed by symmetry.
    for n in (5, 6):
        iid = {(0,)+s: F(1, 4**(n-1)) for s in product(range(4), repeat=n-1)}
        for m, prune in product('ASM', (False, True)):
            rows, d, mean = evaluate(iid, m, prune)
            assert all(v == (k/2 if min(len(a), n-len(a)) == 2 else 0)
                       for a, v in rows.items())
            assert d == [(10-n)*k/2]*n and mean == (10-n)*k/2
    for n in range(5, 14):
        for i, j, h in ((0, 1, 2), (n-1, 0, 1), (2, 4, 0)):
            sizes = [min(len(a)+1, n-len(a)-1) for size in range(1, n-2)
                     for a in combinations(set(range(n))-{i, j, h}, size)]
            assert sizes.count(2) == n-2
            assert len(sizes)-sizes.count(2) == 2**(n-3)-n+1


if __name__ == '__main__':
    geometry()
    signs()
    extension()
    print('Exact patterns, root comparisons, prefix witness and saturation identities agree.')
