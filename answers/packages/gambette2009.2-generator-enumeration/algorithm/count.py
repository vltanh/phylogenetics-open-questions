"""Exact generator-orbit enumeration of rooted networks, in two conventions."""
import argparse
from collections import defaultdict
from fractions import Fraction as Q
from functools import cache
from math import factorial
from generators import generators

ONE={(0,0):1};X={(1,0):1}


def add(*parts):
    p=defaultdict(int)
    for a in parts:
        for key,v in a.items():p[key]+=v
    return {k:v for k,v in p.items() if v}


def scale(a,c):
    return {k:v*c for k,v in a.items() if v*c}


def mul(a,b,n,r):
    p=defaultdict(int)
    for (i,j),v in a.items():
        for (s,t),w in b.items():
            if i+s<=n and j+t<=r:p[i+s,j+t]+=v*w
    return {k:v for k,v in p.items() if v}


def pow_trunc(a,d,n,r):
    res=ONE
    while d:
        if d%2:res=mul(res,a,n,r)
        d//=2
        if d:a=mul(a,a,n,r)
    return res


def seq(a,n,r):
    # 1/(1-a) for a series with zero constant term.
    if a.get((0,0),0):raise ValueError('positive-size components required')
    term=ONE;answer=ONE
    while term:
        term=mul(term,a,n,r);answer=add(answer,term)
    return answer


def cycles(action,lo,hi):
    seen=set();lens=[]
    for x in range(lo,hi):
        if x in seen:continue
        y=x;length=0
        while y not in seen:
            seen.add(y);length+=1;y=action[y]
        lens.append(length)
    return tuple(sorted(lens))


@cache
def signatures(k,reduced):
    total=defaultdict(Q)
    for h in range(1,k+1):
        for gen in generators(h):
            m=len(gen.arcs)
            par={s for group in gen.parallel for s in group}
            for a in gen.actions:
                if reduced:
                    if any(a[s]!=s for s in par|set(range(m,gen.ports))):continue
                    signature=(h,len(gen.sinks),len(gen.parallel),sum(a[s]==s for s in range(m) if s not in par))
                else:
                    signature=(h,cycles(a,0,m),cycles(a,m,gen.ports))
                total[signature]+=Q(1,len(gen.actions))
    return dict(total)


def subst_zeros(f,j,r):
    if j==1:return f
    return {(0,j*s):w for (i,s),w in f.items() if i==0 and j*s<=r}


def original(n,r,k):
    sig=signatures(min(k,r),False)
    f={}
    for _ in range(n+r+1):
        terms=[X,scale(add(mul(f,f,n,r),subst_zeros(f,2,r)),Q(1,2))]
        factors={}
        for (h,arcs,sinks),w in sig.items():
            obj={(0,h):w}
            for j in set(arcs+sinks):
                if j not in factors:
                    g=subst_zeros(f,j,r);factors[j]=(seq(g,n,r),add(ONE,g))
                for factor,d in zip(factors[j],(arcs.count(j),sinks.count(j))):
                    if d:obj=mul(obj,pow_trunc(factor,d,n,r),n,r)
            terms.append(obj)
        new={ij:a for ij,a in add(*terms).items() if ij[0]<=n and ij[1]<=r}
        if new==f:break
        f=new
    return f


def heads(n,k):
    sig=signatures(k,True)
    q=defaultdict(Q)
    unary=seq(X,n,0);double=add(mul(unary,unary,n,0),{(0,0):-1})
    for (h,sink,par,fixed),w in sig.items():
        p=mul(pow_trunc(unary,fixed,n,0),pow_trunc(double,par,n,0),n,0)
        for (i,_),a in p.items():
            if 2<=i+sink<=n:q[i+sink,h]+=a*w
    return dict(q)


def reduced(n,k,max_r=None):
    # With max_r omitted, sum all ranks at u=1 without computing the rank rows.
    cap=0 if max_r is None else max_r
    q=defaultdict(Q)
    if n>=2:q[2,0]=Q(1,2)
    for (i,h),w in heads(n,k).items():q[i,0 if max_r is None else h]+=w
    f={}
    for _ in range(n+1):
        terms=[X];powers={0:ONE,1:f}
        for j in range(2,n+1):powers[j]=mul(powers[j-1],f,n,cap)
        for (j,h),w in q.items():terms.append(mul(powers[j],{(0,h):w},n,cap))
        new={ij:a for ij,a in add(*terms).items() if ij[0]<=n and ij[1]<=cap}
        if new==f:break
        f=new
    return f


def count(f,n,r):
    value=Q(f.get((n,r),0))*factorial(n)
    if value.denominator!=1:raise ArithmeticError('orbit count is not integral')
    return int(value)


if __name__=='__main__':
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('mode',choices=['original','reduced'])
    a.add_argument('--level',type=int,default=3);a.add_argument('--leaves',type=int,default=6)
    a.add_argument('--rank',type=int,help='required for the original class, optional in the reduced class')
    p=a.parse_args()
    if min(p.level,p.leaves)<0 or p.rank is not None and p.rank<0:a.error('bounds must be nonnegative')
    if p.mode=='original' and p.rank is None:a.error('supply a total reticulation bound for the original class')
    f=original(p.leaves,p.rank,p.level) if p.mode=='original' else reduced(p.leaves,p.level,p.rank)
    for n in range(p.leaves+1):
        print(n,*[count(f,n,r) for r in range((p.rank or 0)+1)])
