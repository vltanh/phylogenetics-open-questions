#!/usr/bin/env python3
"""Independent exact checks: recurrence, explicit traces, JC trees, null factors."""
from itertools import product
from fractions import Fraction as F
from solver import dp, theorem, likelihood, witness
import json


def traces(q,m,prev=False):
    if not q:
        yield (0,0,0,0,0,())
        return
    for a,b,da,db,g,t in traces(q[1:],m,False):
        yield a,b,da+(q[0]=='A'),db+(q[0]=='C'),g,('I'+q[0],)+t
    if m:
        for a,b,da,db,g,t in traces(q[1:],m-1,False):
            yield a+(q[0]=='A'),b+(q[0]=='C'),da,db,g,('M'+q[0],)+t
        for a,b,da,db,g,t in traces(q,m-1,True):
            yield a,b,da,db,g+(1 if prev else 2),('D',)+t


def jc(x,v):
    a,b=v
    return ((1+3*x)*a+3*(1-x)*b)/4,((1-x)*a+(3+x)*b)/4


def join(u,v): return u[0]*v[0],u[1]*v[1]


def main():
    cases=0
    for n in range(9):
        for word in product('AC',repeat=n):
            q=''.join(word)
            for m in range(9):
                for d in (F(1),F(3),F(5)):
                    expected=theorem(q,m,d,F(3))
                    observed=dp(q,m,d,F(3))
                    assert expected==observed,(q,m,d,expected,observed)
                    for a,b in expected[1]:
                        w=witness(q,a,b)
                        assert ''.join(x[-1] for x in w)==q
                        assert sum(x.startswith('M') for x in w)<=m
                    cases+=1
    explicit=paths=0
    for n in range(5):
        for word in product('AC',repeat=n):
            q=''.join(word)
            for m in range(5):
                tt=list(traces(q,m)); paths+=len(tt)
                for d in (1,3,5):
                    best=min(d*b+3*(da+db)+g for a,b,da,db,g,_ in tt)
                    counts={(a,b) for a,b,da,db,g,_ in tt if d*b+3*(da+db)+g==best}
                    assert (best,counts)==theorem(q,m,d,3)
                    explicit+=1
    messages={(F(1),F(0))}
    transforms=products=0
    for depth in range(3):
        old=sorted(messages)
        for v in old:
            for x in (F(0),F(1,5),F(1,2),F(4,5),F(1)):
                a,b=jc(x,v); assert a>0 and 0<=b<=a
                pA,pC=a/(a+3*b),b/(a+3*b)
                assert 0<pA and 0<=pC<=F(1,4)
                for k in range(5):
                    for j in range(5):
                        assert pA**k*pC**j<=pA**k*F(1,4)**j
                if not x: assert pA==pC==F(1,4)
                messages.add((a,b)); transforms+=1
        # Exhaustive pairs in a deterministic bounded representative set.
        old=sorted(messages)[:40]
        for u in old:
            for v in old:
                a,b=join(u,v); assert a>0 and 0<=b<=a
                messages.add((a,b)); products+=1
    likelihood_cases=0
    for n in range(7):
        for word in product('AC',repeat=n):
            q=''.join(word)
            for m in range(7):
                k=min(q.count('A'),m); lim=min(q.count('C'),m-k)
                for pa,pc in ((F(3,4),F(1,12)),(F(1,4),F(1,4)),(F(1,2),F(1,6))):
                    score,val,winners=likelihood(q,m,pa,pc)
                    assert winners==[(k,0)]
                    for nullc in (pc/2,pc,2*pc):
                        _,_,full=likelihood(q,m,pa,pc,F(1,4),nullc)
                        target=[(k,lim)] if nullc<pc else ([(k,0)] if nullc>pc else [(k,j) for j in range(lim+1)])
                        assert full==target
                    likelihood_cases+=1
    result={'source_recurrence_cases':cases,'explicit_trace_instances':explicit,
            'explicit_traces':paths,'jc_edge_transforms':transforms,'jc_join_products':products,
            'likelihood_instances':likelihood_cases}
    print(json.dumps(result,indent=2))
    return result

if __name__=='__main__': main()
