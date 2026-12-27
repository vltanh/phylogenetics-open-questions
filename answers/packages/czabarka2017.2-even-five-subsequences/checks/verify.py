#!/usr/bin/env python3
"""Exact diagnostics for induced even patterns and five-leaf energy."""
from fractions import Fraction as F
from functools import lru_cache
from math import comb
import json
import sys
sys.setrecursionlimit(20000)

@lru_cache(maxsize=None)
def shapes(n):
    if n == 1:
        return ((1,),)
    out = []
    for a in range(1, n//2 + 1):
        b = n-a
        sa, sb = shapes(a), shapes(b)
        for left in sa:
            for right in sb:
                if a < b or repr(left) <= repr(right):
                    out.append((left, right))
    return tuple(out)

@lru_cache(maxsize=None)
def nleaves(t):
    return 1 if t == (1,) else nleaves(t[0])+nleaves(t[1])

@lru_cache(maxsize=None)
def copies(t):
    if t == (1,): return 0
    l,r=t; a,b=nleaves(l),nleaves(r)
    return copies(l)+copies(r)+comb(a,2)*comb(b,3)+comb(a,3)*comb(b,2)

def P(n):return F(n*(n-1)*(n-2)*(n-4)*(7*n-11),1260)
def gap(a,b):return F(a*b*(a-b)**2*(7*(a+b)-27),252)

@lru_cache(maxsize=None)
def energy(t):
    if t == (1,):return F(0)
    l,r=t
    return energy(l)+energy(r)+gap(nleaves(l),nleaves(r))

@lru_cache(maxsize=None)
def balanced(n):
    if n == 1:return (1,)
    a=n//2; b=n-a
    return tuple(sorted((balanced(a),balanced(b)),key=repr))

@lru_cache(maxsize=None)
def best(n):
    if n == 1:return 0
    return max(best(a)+best(n-a)+comb(a,2)*comb(n-a,3)+comb(a,3)*comb(n-a,2)
               for a in range(1,n//2+1))

@lru_cache(maxsize=None)
def bestshape_count(n):
    if n == 1:return 1
    target=best(n); total=0
    for a in range(1,n//2+1):
        b=n-a
        score=best(a)+best(b)+comb(a,2)*comb(b,3)+comb(a,3)*comb(b,2)
        if score != target:continue
        if a != b:total+=bestshape_count(a)*bestshape_count(b)
        else:
            x=bestshape_count(a)
            total+=x*(x+1)//2
    return total

@lru_cache(maxsize=None)
def value(n, k):
    if n < k:
        return 0
    if k == 1:
        return n
    return from_split(n // 2, n - n // 2, k)


def from_split(a, b, k):
    i, j = k // 2, (k + 1) // 2
    root = value(a, i) * value(b, j)
    if i != j:
        root += value(a, j) * value(b, i)
    return value(a, k) + value(b, k) + root


def prune(t, bits):
    if not bits:
        return None
    if t == (1,):
        return t
    left, right = t
    width = nleaves(left)
    a = prune(left, bits & ((1 << width) - 1))
    b = prune(right, bits >> width)
    if a is None or b is None:
        return a or b
    return tuple(sorted((a, b), key=repr))


def all_patterns():
    from collections import Counter
    for n in range(1, 11):
        optimum = Counter()
        for tree in shapes(n):
            counts = Counter()
            for bits in range(1, 1 << n):
                k = bits.bit_count()
                if prune(tree, bits) == balanced(k):
                    counts[k] += 1
            if tree == balanced(n):
                assert all(counts[k] == value(n, k) for k in range(1, n + 1))
            assert counts[5] == copies(tree)
            optimum |= counts
        assert all(optimum[k] == value(n, k) for k in range(1, n + 1))
    for n in range(2, 193):
        for k in range(2, n + 1):
            expected = value(n, k)
            assert max(from_split(a, n - a, k) for a in range(1, n // 2 + 1)) == expected
            def relative(j):
                return n * (1 - F(value(n - 1, j), value(n, j)))
            i = k - 1
            floor = F(1, 2) if i == 4 or (i == 3 and n >= 6) else F(1, i)
            assert relative(k) - relative(i) >= floor
            assert relative(k) <= k
            assert 2**k * (value(n//2, k) + value(n-n//2, k)) <= 2 * expected
    assert from_split(4, 6, 8) == value(10, 8) == 9
    return {'all_masks_through': 10, 'split_and_growth_through': 192,
            'eight_in_ten': [from_split(a, 10-a, 8) for a in range(1, 6)]}


def main():
    enumeration=[]
    for n in range(1,19):
        ss=shapes(n); mx=max(map(copies,ss))
        assert mx == best(n), (n,mx,best(n))
        assert copies(balanced(n)) == mx,(n,mx,copies(balanced(n)))
        assert sum(copies(s)==mx for s in ss)==bestshape_count(n)
        for s in ss:
            assert P(n)-copies(s)==energy(s),(n,s)
            assert copies(s)<=P(n)+F(n,63)
        enumeration.append({'n':n,'shapes':len(ss),'max':mx,'maximizers':bestshape_count(n)})
    large=[]
    for h in range(2,11):
        n=2**h
        assert best(n)==P(n)
        if n<=500:
            large.append({'n':n,'pattern':'power-of-two','max':best(n),'shapes':bestshape_count(n)})
    for h in range(0,10):
        n=3*2**h
        assert best(n)==P(n)+F(n,63)
        assert bestshape_count(n)==1
        if n<=500:
            large.append({'n':n,'pattern':'triple-power-of-two','max':best(n),'shapes':1})
    # At each n>=5, the only maximizing root-split size is floor(n/2).
    for n in range(1,2001):
        assert best(n)==copies(balanced(n)), ('even tree not optimal',n)
        assert best(n) <= P(n)+F(n,63)
        if n>=5:
            winning_roots=[a for a in range(1,n//2+1)
               if best(a)+best(n-a)+comb(a,2)*comb(n-a,3)+comb(a,3)*comb(n-a,2)==best(n)]
            assert winning_roots == [n//2], (n,winning_roots)
    # For each nonbalanced root with n>=7, the explicit universal
    # energy separation is positive. Check it independently of best().
    for n in range(7,2001):
        assert F((n*n-4)*(7*n-27),252)-F(n,63)>F(n**3,108)
    out={'all_patterns': all_patterns(), 'method':'independent exact rational enumeration/dynamic programming',
         'exhaustive_shapes':enumeration,'subsequences':sorted(large,key=lambda x:x['n']),
         'dp_checked_n':2000,'all_n_balanced_optimal_through':2000,'every_maximizing_root_balanced_from_n':5}
    path=__import__('pathlib').Path(__file__).with_name('results.json')
    path.write_text(json.dumps(out,indent=2)+'\n')
    print(json.dumps({'enumerated_through':18,'shapes_at_18':len(shapes(18)),
                      'dp_through':2000,'n8_count':bestshape_count(8),
                      'n16_count':bestshape_count(16)},indent=2))

if __name__=='__main__':main()
