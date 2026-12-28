#!/usr/bin/env python3
"""Decide all-rate recovery of JC quartet 01|23 for commensurable lengths."""
import argparse
from fractions import Fraction as F
from functools import lru_cache, reduce
from itertools import combinations, product, zip_longest
from math import gcd, lcm
import json

# Integer coefficients in ascending order. The zero polynomial is ().
def trim(a):
    a = list(a)
    while a and a[-1] == 0:
        a.pop()
    return tuple(a)


def lin(a, b, factor=1):
    return trim(x + factor*y for x, y in zip_longest(a, b, fillvalue=0))


def primitive(p):
    if not p:
        return ()
    d = lcm(*(x.denominator for x in p))
    q = [int(x*d) for x in p]
    g = gcd(*q)
    return tuple(x//g for x in q)


def derivative(p):
    return trim(i*x for i, x in enumerate(p) if i)


def remainder(p, q):
    while p and len(p) >= len(q):
        p = lin(p, (0,)*(len(p)-len(q)) + q, -F(p[-1], q[-1]))
    return primitive(p)


@lru_cache(maxsize=2048)
def sturm(p):
    seq = [p]
    q = derivative(p)
    while q:
        seq.append(q)
        p, q = q, tuple(-x for x in remainder(p, q))
    return seq


def value(p, z):
    v = 0
    for a in reversed(p):
        v = z*v + a
    return v


def side(p, z, direction):
    """Sign immediately to the left or right, including at a multiple root."""
    parity = 1
    while p:
        v = value(p, z)
        if v:
            return parity * (1 if v > 0 else -1)
        p = derivative(p)
        parity *= direction
    return 0


def variations(p, z, direction):
    signs = [side(q, z, direction) for q in sturm(p)]
    return sum(a != b for a, b in zip(signs, signs[1:]))


def roots(p, lo=0, hi=1):
    """Number of distinct roots strictly inside (lo, hi), for p nonzero."""
    if not p:
        raise ValueError('Zero polynomial')
    return variations(p, lo, 1) - variations(p, hi, -1)


def strictly_positive(p):
    return side(p, 0, 1) > 0 and roots(p) == 0


def covers(rows):
    """At each z in (0,1), at least one row must have value >= 0."""
    rows = set(map(primitive, rows))
    if () in rows:
        return True
    stack = [(F(0), F(1), rows)]
    while stack:
        a, b, ps = stack.pop()
        if any(all(side(p, z, d) < 0 for p in ps) for z, d in ((a, 1), (b, -1))):
            return False
        active = []
        for p in ps:
            k = roots(p, a, b)
            if k:
                active.append((p, k))
            elif side(p, a, 1) > 0:
                break
        else:
            # Rows without a root here are negative throughout. If all remaining
            # roots coincide, the endpoint signs cover both sides and the tie.
            if all(k == 1 for p, k in active):
                g = active[0][0]
                for p, _ in active[1:]:
                    while p:
                        g, p = p, remainder(g, p)
                    if len(g) == 1:
                        break
                if roots(g, a, b):
                    continue
            mid = (a+b)/2
            use = [p for p, _ in active]
            # Failure is open, so omitting a midpoint cannot hide a violation.
            stack.extend([(a, mid, use), (mid, b, use)])
    return True


def events(lengths):
    """Weight polynomials scaled by 4^6 from the finite JC site law."""
    if len(lengths) != 5 or any(type(t) is not int or t <= 0 for t in lengths):
        raise ValueError('Use positive integer edge lengths in a common unit.')
    q = [()] * 3
    R = [[()] * 3 for _ in range(4)]
    pairs = [list(combinations([i for i in range(4) if i != a], 2)) for a in range(4)]
    # Fix the first base, summing its four relabellings by symmetry.
    for b, c, d in product(range(4), repeat=3):
        s = (0, b, c, d)
        w = ()
        for x, y in product(range(4), repeat=2):
            t = (4,)
            for length, u, v in zip(lengths, s+(x,), (x, x, y, y, y)):
                t = lin(t, (0,)*length+t, 3 if u == v else -1)
            w = lin(w, t)
        for j in range(1, 4):
            k, l = [i for i in range(1, 4) if i != j]
            if s[0] == s[j] != s[k] == s[l]:
                q[j-1] = lin(q[j-1], w)
        for i, choices in enumerate(pairs):
            for j, (k, l) in enumerate(choices):
                last = 6-i-k-l
                if s[i] != s[k] == s[l] and s[i] != s[last]:
                    R[i][j] = lin(R[i][j], w)
    return q, R


def uniform(lengths):
    (p, u, v), r = events(lengths)
    candidates = {reduce(lin, row) for row in product(*r)}
    if not all(strictly_positive(primitive(lin(t, f, -12))) for t in candidates for f in (u, v)):
        return False
    return covers(lin(tuple(12*x for x in p), t, -1) for t in candidates)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('edges', nargs=5, type=F, help='pendants 0,1,2,3 then internal length')
    lengths = parser.parse_args().edges
    if min(lengths) <= 0:
        parser.error('All lengths must be positive.')
    steps = primitive(lengths)
    print(json.dumps({'integer_steps': steps, 'successful_uniform_fractions': ['1/3'] if uniform(steps) else []}))
