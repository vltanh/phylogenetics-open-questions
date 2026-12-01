"""Exact minimizing profiles and counts of unordered depth-variance minimizers."""
from collections import defaultdict
from fractions import Fraction as Q
from functools import cache
from itertools import product
from math import comb


def types(n, pruned=False):
    if n<1:
        raise ValueError(n)
    m=n.bit_length()-1
    if n==2**m:
        return [((0,)*m+(n,),0)]
    solutions=[]
    for H in (m+1,m+2):
        bound=sum(t*t for t in range(1,m))+m
        Q=2**H-n
        if pruned:
            intervals=((Q-4*bound,Q+m),(Q-n+1,Q-n+2*m+4*bound))
            masks={x for lo,hi in intervals for x in range(max(0,(lo+31)//32)*32,hi+1,32) if x<2**(H-1)}
        else:
            masks=range(0,2**max(5,H-1),32)
        for mask in masks:
            I=[r for r in range(5,H-1) if mask>>r&1]
            c=2**H-sum(2**r-1 for r in I)
            u=c-n
            v=n-u-len(I)
            if u<0 or v<1:
                continue
            hist=[0]*(H+1)
            for r in I:
                hist[H-r]=1
            hist[-2:]=u,v
            B=sum(I)
            A=3*c+sum(r*r for r in I)+2*B
            solutions.append((tuple(hist),A*n-(c+B)**2-2*n*n))
    best=min(v for _,v in solutions)
    return [(h,v) for h,v in solutions if v==best]


@cache
def profile_count(hist):
    """Unordered child multisets; Kraft determines the last-level child count."""
    if hist[0]:
        return int(hist[0]==1 and not any(hist[1:]))
    if len(hist)==1:
        return 0
    child=hist[1:]
    H=len(child)-1
    slots=1<<H
    if sum(x*(1<<(H-j)) for j,x in enumerate(child))!=2*slots:
        return 0
    ans=0
    pivot=max(range(H+1),key=child.__getitem__)
    other=[k for k in range(H+1) if k!=pivot]
    for prefix in product(*(range(child[k]+1) for k in other)):
        residual=slots-sum(x*(1<<(H-k)) for k,x in zip(other,prefix))
        value,remainder=divmod(residual,1<<(H-pivot))
        if remainder or value<0 or value>child[pivot]:
            continue
        entries=list(prefix)
        entries.insert(pivot,value)
        a=tuple(entries)
        b=tuple(x-y for x,y in zip(child,a))
        if a>b:
            continue
        x=profile_count(a)
        if a==b:
            ans+=x*(x+1)//2
        else:
            ans+=x*profile_count(b)
    return ans


def multiset_counts(N):
    prev=[0]*(N+1)
    prev[1]=1
    result=prev[:]
    for h in range(1,N.bit_length()):
        terms=[1]+[0]*N
        for j,mult in enumerate(prev):
            if not mult:
                continue
            nxt=[0]*(N+1)
            for t in range(N//j+1):
                factor=comb(mult+t-1,t)
                for k in range(N-t*j+1):
                    nxt[k+t*j]+=terms[k]*factor
            terms=nxt
        terms[0]-=1
        prev=[a-b for a,b in zip(terms,prev)]
        result=[a+b for a,b in zip(result,prev)]
    return result


@cache
def shapes(n):
    if n==1:
        return [((),(1,))]
    out=[]
    for i in range(1,n//2+1):
        j=n-i
        for a,p in shapes(i):
            for b,q in shapes(j):
                if i==j and a>b:
                    continue
                h=[0]*(1+max(len(p),len(q)))
                for s in (p,q):
                    for k,v in enumerate(s):
                        h[k+1]+=v
                out.append(((a,b),tuple(h)))
    return out


def score(h):
    return sum(h)*sum(i*i*q for i,q in enumerate(h))-sum(i*q for i,q in enumerate(h))**2


def local_cherries(height,cap):
    p=[1,1]+[0]*(cap-1)
    for _ in range(height):
        p=[(sum(p[i]*p[j-i] for i in range(j+1))+
            (p[j//2] if j%2==0 else 0))//2 for j in range(cap+1)]
    return p


def cells(m):
    """Partition each type's feasible orders by the exact open affine half-lines."""
    lo,hi=2**m+1,2**(m+1)-1
    rows=[]
    for H in (m+1,m+2):
        for mask in range(0,2**max(5,H-1),32):
            I=tuple(i for i in range(5,H-1) if mask>>i&1)
            c=2**H-sum(2**i-1 for i in I)
            A=3*c+sum(i*i+2*i for i in I)
            B=(c+sum(I))**2
            left,right=max(lo,(c+len(I))//2+1),min(hi,c)
            if left<=right:
                rows.append((H,I,c,A,B,left,right))
    result=defaultdict(list)
    for H,I,c,A,B,lo,hi in rows:
        live=[(lo,hi)]
        for _,_,_,a,b,l,r in rows:
            slope=a-A
            rhs=b-B
            if slope>0:
                r=min(r,(rhs-1)//slope)
            elif slope<0:
                l=max(l,rhs//slope+1)
            elif rhs<=0:
                continue
            if l<=r:
                live=[interval for x,y in live for interval in
                      ((x,min(y,l-1)),(max(x,r+1),y)) if interval[0]<=interval[1]]
        for l,r in live:
            for n in range(l,r+1):
                hist=[0]*(H+1)
                for i in I: hist[H-i]=1
                hist[-2:]=c-n,2*n-c-len(I)
                result[n].append((tuple(hist),A*n-B-2*n*n))
    return result


def main():
    for n in range(1,18):
        allowed=types(n)
        rows=shapes(n)
        low=min(score(h) for _,h in rows)
        counts=defaultdict(int)
        for _,h in rows:
            if score(h)==low:
                counts[h]+=1
        assert dict(counts)=={h:profile_count(h) for h,_ in allowed}
        assert all(v==low for _,v in allowed)
    for n in range(1,1025):
        assert all(score(h)==v and sum(h)==n for h,v in types(n))
    for n in range(5,4097):
        assert set(types(n))==set(types(n,pruned=True))
    for h in (27,28,32,40):
        tied=types(2**h-66961149,pruned=True)
        assert len(tied)==2 and {len(p)-1 for p,_ in tied}=={h,h+1}
        assert tied[0][1]==tied[1][1]
    assert [(s,profile_count(h)) for h,s in types(184)]==[(8055,26463)]
    print('First reported tied order checked at n=67,256,579; also family parameters 28,32,40')
    print('184:',[(h,s,profile_count(h)) for h,s in types(184)])
    for m in range(1,12):
        for n,profiles in cells(m).items():
            assert set(profiles)==set(types(n))
        assert len(cells(m))==2**m-1
    one=local_cherries(5,9)
    other=local_cherries(6,9)
    assert sum(one[i]*other[9-i] for i in range(10))==26463
    assert multiset_counts(24)[1:]==[1,1,1,2,2,4,4,8,9,16,20,37,47,80,111,183,256,413,591,940,1373,2159,3214,5067]
    print('Whole-block integer interval formulas through 4095; independent cherry-orbit calculation at 184')
    print('arbitrary 1-24:',multiset_counts(24)[1:])


if __name__=='__main__':
    main()
