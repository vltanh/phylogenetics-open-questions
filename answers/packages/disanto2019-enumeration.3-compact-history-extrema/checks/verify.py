#!/usr/bin/env python3
"""Independent exact checks; no third-party modules and no Lean invocation."""
from functools import lru_cache
from math import comb
import json

@lru_cache(None)
def shapes(leaves):
    if leaves == 1:
        return ((),)
    return tuple((a, b) for k in range(1, leaves // 2 + 1)
                 for a in shapes(k) for b in shapes(leaves-k)
                 if k != leaves-k or repr(a) <= repr(b))

def size(t):
    return 0 if not t else 1 + size(t[0]) + size(t[1])

def chain(t):
    return not t or (not t[0] and chain(t[1])) or (not t[1] and chain(t[0]))

def intervals(t, off=0):
    if not t:
        return []
    left, right = t
    return (intervals(left, off) + intervals(right, off+size(left))
            + [(off, size(t))])

def extended_counts(t):
    """Coefficient u counts assignments of total u satisfying all capacities."""
    if not t:
        return (1,)
    a, b = map(extended_counts, t)
    conv = [0] * (len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            conv[i+j] += x*y
    result, partial = [], 0
    for u in range(len(conv)+1):
        if u < len(conv):
            partial += conv[u]
        result.append(partial)
    return tuple(result)

def compositions(total, parts):
    if parts == 0:
        if total == 0:
            yield ()
        return
    if parts == 1:
        yield (total,)
        return
    for value in range(total+1):
        for rest in compositions(total-value, parts-1):
            yield (value,)+rest

def cat_vectors(n):
    return [x for x in compositions(n,n)
            if all(sum(x[:k]) <= k for k in range(n+1))]

def is_compact(t, x):
    return len(x) == size(t) and sum(x) == size(t) and all(
        sum(x[a:a+length]) <= length for a,length in intervals(t))

def catalan(n):
    return comb(2*n,n)//(n+1)

def broom(k):
    t=(((),()),((),()))
    for _ in range(k):
        t=((),t)
    return t

def run():
    totals = dict(shapes_checked=0, direct_labelings=0, missing_witnesses=0,
                  runner_up_injections=0)
    rows=[]
    for leaves in range(1,13):
        n=leaves-1
        counts=[]
        for t in shapes(leaves):
            got=extended_counts(t)[-1]
            assert got <= catalan(n)
            assert (got == catalan(n)) == chain(t)
            counts.append(got)
            totals['shapes_checked']+=1
            if not chain(t):
                cherries=[a for a,s in intervals(t) if s==1 and a>0]
                assert cherries
                j=cherries[0]
                assert j+1<n
                w=tuple(j+1 if i==j else n-j-1 if i==n-1 else 0 for i in range(n))
                assert all(sum(w[:k])<=k for k in range(n+1))
                assert not is_compact(t,w)
                totals['missing_witnesses']+=1
                if leaves<=8:
                    images=[]
                    for x in cat_vectors(n-2):
                        it=iter(x)
                        z=tuple(0 if i==0 else 2 if i==j else next(it) for i in range(n))
                        assert sum(z)==n
                        assert all(sum(z[:k])<=k for k in range(n+1))
                        assert not is_compact(t,z)
                        images.append(z)
                        totals['runner_up_injections']+=1
                    assert len(set(images))==catalan(n-2)
                assert got+catalan(n-2)<=catalan(n)
        rows.append(dict(leaves=leaves,shapes=len(counts),minimum=min(counts),
                         maximum=max(counts),catalan=catalan(n)))
        if leaves<=9:
            cats=cat_vectors(n)
            assert len(cats)==catalan(n)
            for t in shapes(leaves):
                direct=sum(is_compact(t,x) for x in compositions(n,n))
                assert direct==extended_counts(t)[-1]
                totals['direct_labelings']+=comb(2*n-1,n-1) if n else 1
    for k in range(35):
        assert extended_counts(broom(k))[-1]+catalan(k+1)==catalan(k+3)
    totals['sharp_family_sizes']=35
    print(json.dumps({'checks':totals,'counts':rows},indent=2))

if __name__=='__main__':
    run()
