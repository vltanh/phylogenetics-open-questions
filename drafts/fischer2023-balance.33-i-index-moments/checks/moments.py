"""Conditional first two raw moments by eligible-node count."""
from fractions import Fraction as Q
from math import comb
from collections import defaultdict


def toll(n,i,corrected):
    if n<4:return Q()
    v=Q(max(i,n-i)-(n+1)//2,n-1-(n+1)//2)
    return v*Q(n-1,n) if corrected and n%2==0 else v


def table(N,yule,corrected):
    rows=[{}, {0:(1,Q(),Q())}]
    for n in range(2,N+1):
        row=defaultdict(lambda:[0,Q(),Q()])
        for i in range(1,n//2+1):
            j=n-i
            weight=(comb(n-2,i-1) if yule else 1)*(1 if i==j else 2)
            t=toll(n,i,corrected)
            for a,(p3,m3,s3) in rows[i].items():
                for b,(p4,m4,s4) in rows[j].items():
                    p=p3*p4
                    m=m3*p4+p3*m4
                    s=s3*p4+p3*s4+2*m3*m4
                    v=row[a+b+(n>=4)]
                    v[0]+=weight*p
                    v[1]+=weight*(m+t*p)
                    v[2]+=weight*(s+2*t*m+t*t*p)
        rows.append(dict(row))
    return rows


def moments(row,mean_index):
    z=sum(p for p,_,_ in row.values())
    m=sum((s/(k if mean_index else 1)) for k,(_,s,_) in row.items() if k or not mean_index)/z
    s=sum((r/(k*k if mean_index else 1)) for k,(_,_,r) in row.items() if k or not mean_index)/z
    return Q(m),Q(s)-Q(m)**2
