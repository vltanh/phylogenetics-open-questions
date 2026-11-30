#!/usr/bin/env python3
"""Independent exact arithmetic checks; this does not compile Lean."""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import comb
import json

@lru_cache(None)
def shapes(n):
    if n == 1:
        return (None,)
    out = []
    for k in range(1, n // 2 + 1):
        for a in shapes(k):
            for b in shapes(n-k):
                if k < n-k or repr(a) <= repr(b):
                    out.append((a,b))
    return tuple(out)

def leaf_count(t):
    return 1 if t is None else leaf_count(t[0]) + leaf_count(t[1])

def cherries_graph(t):
    """Count cherries from an independently constructed adjacency graph."""
    adj = []
    def vertex():
        adj.append(set())
        return len(adj)-1
    def edge(a,b):
        adj[a].add(b); adj[b].add(a)
    def walk(q):
        v = vertex()
        if q is not None:
            edge(v,walk(q[0])); edge(v,walk(q[1]))
        return v
    root = walk(t)
    edge(root,vertex())
    return sum(comb(sum(len(adj[w]) == 1 for w in ns),2)
               for ns in adj if len(ns) == 3)

@lru_cache(None)
def subset_dp(t,r):
    """Uncompressed exact Fitch root-set recurrence, with actual bit masks."""
    if t is None:
        return {1 << a:(1,0,0,0) for a in range(r)}
    out = {}
    for a,pa in subset_dp(t[0],r).items():
        for b,pb in subset_dp(t[1],r).items():
            inter = a & b
            state,shift = (inter,0) if inter else (a|b,1)
            dst = out.setdefault(state,[0]*4)
            for i,vi in enumerate(pa):
                for j,vj in enumerate(pb):
                    if i+j+shift <= 3:
                        dst[i+j+shift] += vi*vj
    return {a:tuple(p) for a,p in out.items()}

def exact_counts(t,r):
    """Attach the distinguished extra leaf without using the closed formula."""
    out=[0]*4
    for state,p in subset_dp(t,r).items():
        size=state.bit_count()
        for k,v in enumerate(p):
            out[k] += size*v
            if k<3:
                out[k+1] += (r-size)*v
    return out

def closed(n,r,c):
    x=r-1
    return [r,
            r*x*(2*n-3),
            r*x*((2*n*n-9*n+10)*x-3*n+8),
            r*(Q(x**3*(4*n**3-36*n*n+107*n-105),3)
              +x*x*(-2*c-6*n*n+37*n-51)+x*(2*c+8*n-34))]

def brute_counts(t,r):
    m=leaf_count(t)
    out=Counter()
    def fitch(q,chars):
        if q is None:
            return 1 << next(chars),0
        a,ca=fitch(q[0],chars);b,cb=fitch(q[1],chars)
        return (a&b,ca+cb) if a&b else (a|b,ca+cb+1)
    for coloring in product(range(r),repeat=m+1):
        a,k=fitch(t,iter(coloring[:-1]));b=1 << coloring[-1]
        out[k+(not (a&b))] += 1
    return [out[k] for k in range(4)]

def main():
    recurrence_checks=brute_checks=0
    for n in range(4,13):
        for t in shapes(n-1):
            c=cherries_graph(t)
            for r in (2,3,4,5):
                got=exact_counts(t,r)
                expected=closed(n,r,c)
                assert got == expected,(n,r,t,c,got,expected)
                recurrence_checks+=1
    for n in range(2,8):
        for t in shapes(n-1):
            for r in (2,3,4,5):
                got=exact_counts(t,r)
                expected=brute_counts(t,r)
                assert got == expected,(n,r,t,got,expected)
                brute_checks+=1
    # Every same-size pair with equal c has the same degree-three count;
    # every additional cherry changes it by the asserted constant.
    difference_checks=0
    for n in range(4,13):
        for r in (3,4,5):
            ts=shapes(n-1)
            base=ts[0]
            for t in ts:
                assert exact_counts(t,r)[3]-exact_counts(base,r)[3] == \
                    -2*r*(r-1)*(r-2)*(cherries_graph(t)-cherries_graph(base))
                difference_checks+=1
    examples=[]
    for t in shapes(5):
        c=cherries_graph(t)
        if c not in {e['cherries'] for e in examples}:
            examples.append({'n':6,'cherries':c,'r3':exact_counts(t,3)[3],
                             'r4':exact_counts(t,4)[3],'r5':exact_counts(t,5)[3]})
    result={'status':'passed','subset_recurrence_checks':recurrence_checks,
            'direct_coloration_enumeration_checks':brute_checks,
            'difference_checks':difference_checks,'examples':examples,
            'lean_compilation':'not run (user requested draft without compilation)'}
    print(json.dumps(result,indent=2))

if __name__=='__main__':
    main()
