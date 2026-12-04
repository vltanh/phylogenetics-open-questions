"""Exact minimizing profiles and counts of unordered depth-variance minimizers."""
from collections import defaultdict
from fractions import Fraction as Q
from functools import cache
from itertools import product
from math import comb


def types(n, pruned=False):
    if type(n) is not int or n < 1:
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
    import argparse
    import json

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("leaves", type=int)
    parser.add_argument("--count", action="store_true", help="Count the binary shapes in each minimizing profile.")
    args = parser.parse_args()
    if args.leaves < 1:
        parser.error("leaves must be positive")
    rows = []
    for histogram, value in types(args.leaves, pruned=True):
        row = {"depth_profile": histogram, "variance_numerator": value,
               "variance": str(Q(value, args.leaves**2))}
        if args.count:
            row["shapes"] = profile_count(histogram)
        rows.append(row)
    print(json.dumps(rows, indent=2))


if __name__ == "__main__":
    main()
