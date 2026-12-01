from collections import defaultdict
from functools import lru_cache
from fractions import Fraction
from math import factorial

def canon(es): return tuple(sorted(tuple(sorted(e)) for e in es))

def trees(n):
    ts=[canon([(0,-1),(1,-1),(2,-1)])]
    for leaf in range(3,n):
        new=[]
        v=-leaf
        for t in ts:
            for e in t:
                a,b=e
                new.append(canon([f for f in t if f!=e]+[(a,v),(b,v),(v,leaf)]))
        ts=new
    return ts

@lru_cache(None)
def literal_histories(es):
    adj=defaultdict(set)
    for a,b in es: adj[a].add(b); adj[b].add(a)
    leaves={a for a in adj if len(adj[a])==1}
    if len(leaves)==3: return 1
    total=0
    for v,ns in adj.items():
        if len(ns)!=3: continue
        kids=ns&leaves
        if len(kids)==2:
            total+=literal_histories(canon([e for e in es if not kids.intersection(e)]))
    return total

def hook(es):
    adj=defaultdict(list)
    for a,b in es:
        if a<0 and b<0: adj[a].append(b); adj[b].append(a)
    if not adj:return 1
    m=len(adj)
    total=Fraction(0)
    for root in adj:
        prod=1
        def visit(v,p):
            nonlocal prod
            sz=1+sum(visit(w,v) for w in adj[v] if w!=p)
            if p is not None: prod*=sz
            return sz
        visit(root,None)
        total+=Fraction(factorial(m-1),prod)
    assert total.denominator==1
    return total.numerator

if __name__=='__main__':
    for n in range(3,9):
        values=[]
        for es in trees(n):
            raw=literal_histories(es)
            assert raw==hook(es),(n,es,raw,hook(es))
            if n>=4: assert raw%2==0
            values.append(raw if n==3 else raw//2)
        expected=1 if n==3 else factorial(n)*factorial(n-1)//(3*2**n)
        assert sum(values)==expected
        assert min(values)==(1 if n==3 else 2**(n-4))
        print(n,len(values),min(values),max(values),sum(values),flush=True)
    print('PASS: literal cherry-agglomeration, hook formula, global total, and minimum through eight taxa')
