#!/usr/bin/env python3
"""Independent exact checks of the constructions; not a replacement for Lean."""
from fractions import Fraction as F
from itertools import product
from random import Random

STATES = range(4)
PATTERNS = list(product(STATES, repeat=4))
SIGN = [1, 1, -1, -1]
FLIP = [2, 3, 0, 1]
SPLITS = [((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2))]


def flat(p, split):
    a, b = split
    out = [[F(0) for _ in range(16)] for _ in range(16)]
    for x in PATTERNS:
        out[4*x[a[0]]+x[a[1]]][4*x[b[0]]+x[b[1]]] = p[x]
    return out


def rank(matrix):
    a = [row[:] for row in matrix]
    r = 0
    for j in range(len(a[0])):
        k = next((k for k in range(r, len(a)) if a[k][j]), None)
        if k is None:
            continue
        a[r], a[k] = a[k], a[r]
        pivot = a[r][j]
        a[r] = [v/pivot for v in a[r]]
        for k in range(r+1, len(a)):
            coeff = a[k][j]
            if coeff:
                a[k] = [u-coeff*v for u, v in zip(a[k], a[r])]
        r += 1
    return r


def contrast(p):
    return sum(SIGN[x[0]]*SIGN[x[1]]*p[x] for x in PATTERNS)


def recode(p):
    return {x: p[(FLIP[x[0]], *x[1:])] for x in PATTERNS}


def tv(p, q):
    return sum(abs(p[x]-q[x]) for x in PATTERNS)/2


def check_probability(p):
    assert sum(p.values()) == 1
    assert min(p.values()) > 0


def main():
    uniform = {x: F(1, 256) for x in PATTERNS}
    for a in [F(1, 7), F(1, 2), F(9, 10)]:
        p = {x: (1-a*SIGN[x[0]]*SIGN[x[1]])/256 for x in PATTERNS}
        check_probability(p)
        assert contrast(p) == -a
        assert tv(p, uniform) == a/2
        for leaf in range(4):
            for state in STATES:
                assert sum(p[x] for x in PATTERNS if x[leaf] == state) == F(1, 4)
        assert [rank(flat(p, s)) for s in SPLITS] == [1, 2, 2]

    for b in [F(1, 5), F(1, 2), F(4, 5)]:
        def jc(r, i):
            return (b if r == i else 0)+(1-b)/4
        p = {x: sum(F(1, 4)*jc(r, x[0])*jc(r, x[1])*jc(r, x[2])*jc(r, x[3])
                    for r in STATES) for x in PATTERNS}
        q = recode(p)
        check_probability(p)
        check_probability(q)
        assert contrast(p) == b*b
        assert contrast(q) == -b*b
        assert tv(q, uniform) >= b*b/2
        for s in SPLITS:
            before, after = flat(p, s), flat(q, s)
            assert after == [before[4*FLIP[i//4]+i%4] for i in range(16)]

    rng = Random(201903)
    data = [rng.choice(PATTERNS) for _ in range(137)]
    p = {x: F(data.count(x), len(data)) for x in PATTERNS}
    recoded_data = [(FLIP[x[0]], *x[1:]) for x in data]
    q = {x: F(recoded_data.count(x), len(data)) for x in PATTERNS}
    assert q == recode(p)
    for s in SPLITS:
        before, after = flat(p, s), flat(q, s)
        assert after == [before[4*FLIP[i//4]+i%4] for i in range(16)]
    print('PASS: exact normalization, full support, all marginals, ranks [1,2,2],')
    print('      sharp TV witness, positive JC-star collision, and samplewise recoding.')


if __name__ == '__main__':
    main()
