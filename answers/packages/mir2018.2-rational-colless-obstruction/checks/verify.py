#!/usr/bin/env python3
"""Independent exact checks; no Lean compiler is invoked.

Every certificate cell is checked against a multinomial formula, separately
from the recurrence used in Lean. Small explicit tree witnesses use exact
Fraction arithmetic and actual recursively defined indices.
"""
from __future__ import annotations
from functools import lru_cache
from fractions import Fraction
from math import factorial, prod
from pathlib import Path
import json
import re

ROOT = Path(__file__).resolve().parents[1]
P, R = 110075314176, 110418503325


def multinomial_count(a: int, b: int) -> int:
    return sum(factorial(a + b - j) //
               (factorial(a - 2*j) * factorial(b) * factorial(j))
               for j in range(a // 2 + 1))


@lru_cache(None)
def words(a: int, b: int) -> tuple[tuple[int, ...], ...]:
    if a == 0:
        return ((3,) * b,)
    out = [(2,) + w for w in words(a - 1, b)]
    if b:
        out += [(3,) + w for w in words(a, b - 1)]
    if a >= 2:
        out += [(4,) + w for w in words(a - 2, b)]
    return tuple(out)


def weight(w, f):
    ans = f[0]
    for d in reversed(w):
        ans = f[d] + d * ans
    return ans


def regular(w):
    if not w:
        return ()
    child = regular(w[1:])
    return (child,) * w[0]


def canonical(t):
    return tuple(sorted(canonical(c) for c in t))


def symmetric(t):
    return all(symmetric(c) for c in t) and len({canonical(c) for c in t}) <= 1


def fsize(t, f):
    return f[len(t)] + sum(fsize(c, f) for c in t)


def index(t, f):
    # Range is a nonnegative permutation-invariant dissimilarity whose zero
    # set is exactly the constant tuples.
    if not t:
        return Fraction(0)
    sizes = [fsize(c, f) for c in t]
    return max(sizes) - min(sizes) + sum(index(c, f) for c in t)


def small_witness(f):
    for total in range(1, 18):
        for b in range(total + 1):
            a = total - b
            if 2**a * 3**b > 100000:
                continue
            seen = {}
            for w in words(a, b):
                value = weight(w, f)
                if value in seen:
                    return seen[value], w
                seen[value] = w
    raise AssertionError('Illustrative search bound exhausted')


def main():
    src = (ROOT/'lean/CollessObstruction/Counts.lean').read_text()
    cells = re.findall(r'theorem count_(\d+)_(\d+) : codeCount \d+ \d+ = (\d+)', src)
    assert len(cells) == 225
    for a, b, value in cells:
        assert int(value) == multinomial_count(int(a), int(b)), (a, b)
    assert multinomial_count(24, 8) == R
    assert 2**24 * 3**8 == P and R > P
    small_families = 0
    for a in range(7):
        for b in range(4):
            W = words(a, b)
            assert len(W) == len(set(W)) == multinomial_count(a, b)
            assert all(prod(w) == 2**a * 3**b for w in W)
            assert all(set(w) <= {2, 3, 4} for w in W)
            small_families += 1
    examples = []
    profiles = [
        {0:Fraction(1),2:Fraction(1),3:Fraction(1),4:Fraction(1)},
        {0:Fraction(0),2:Fraction(2),3:Fraction(3),4:Fraction(4)},
        {0:Fraction(7,11),2:Fraction(4),3:Fraction(8),4:Fraction(16)},
        {0:Fraction(5,13),2:Fraction(1,2),3:Fraction(2,3),4:Fraction(3,5)},
    ]
    for f in profiles:
        u, v = small_witness(f)
        assert u != v and prod(u) == prod(v) and weight(u, f) == weight(v, f)
        T, U = regular(u), regular(v)
        assert canonical(T) != canonical(U)
        assert symmetric(T) and symmetric(U) and not symmetric((T, U))
        assert fsize(T, f) == fsize(U, f) and index((T, U), f) == 0
        examples.append({'weights': {str(k): str(vv) for k,vv in f.items()},
                         'left_word':u, 'right_word':v,
                         'child_leaves':prod(u), 'common_weight':str(weight(u,f))})
    print(json.dumps({'certificate_cells':len(cells), 'small_families':small_families,
                      'P':P,'R':R,'surplus':R-P,'witnesses':examples}, indent=2))


if __name__ == '__main__':
    main()
