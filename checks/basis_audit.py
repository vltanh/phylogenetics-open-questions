"""Independent finite Yule audit of the coefficients used in the tree-balance papers."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import cache
from itertools import combinations_with_replacement

@cache
def sample(n):
    if n==1: return {():F(1)}
    result=defaultdict(F)
    for i in range(1,n):
        for a,pa in sample(i).items():
            for b,pb in sample(n-i).items():
                result[tuple(sorted([a,b]))]+=pa*pb/(n-1)
    return result

@cache
def daughter(t):
    if not t: return 1,Counter()
    i,s=daughter(t[0]);j,r=daughter(t[1])
    c=s+r;c[tuple(sorted((i,j)))]+=1
    return i+j,c

def p(i,j): return F(1+(i!=j),i+j-1)
def HM(n,k=1):return sum((F(1,i**k) for i in range(1,n+1)),F(0))

def closed(n):
    t=n//2; a=HM(n-1)-HM(t)
    if n%2:
        j=2*n*(1-a)-2
        x=F(4*n*(n-2)*a-n+3,6*(n-2)**2)
    else:
        j=2*n*(HM(t-1)-HM(n-1)+1)
        x=F(4*n*(n-1)*(HM(n)-HM(t))-n,6*(n-1)*(n-2))
    I=n*(HM(n-(n%2))-HM(t)-F(5,12))
    stairs2=(2*n*HM(n-1,2)-n*HM(t,2)-2*a-n+1)/(n-1)
    return [x,I,F(n-2,4),j,j/(n-1),stairs2]

def tolls(i,j,n):
    s=i+j
    ordinary=F(j-(s+1)//2,(s-1)-(s+1)//2) if s>=4 else F(0)
    return [F(j-i,(s-2)*(n-2)) if s>2 else F(0), ordinary, ordinary*(F(s-1,s) if s%2==0 else 1),
            int(i!=j),F(int(i!=j),n-1),F(i,j*(n-1))]

def nclades(n,r):return 1 if n==r else F(2*n,r*(r+1)) if n>r else 0

def check(n):
    coords=[(i,j) for i in range(1,n//2+1) for j in range(i,n-i+1)]
    obs=[(weight,daughter(t)[1]) for t,weight in sample(n).items()]
    mean={ij:sum(w*c[ij] for w,c in obs) for ij in coords}
    by_size=[(w,Counter({s:sum(k for (i,j),k in c.items() if i+j==s) for s in range(2,n+1)})) for w,c in obs]
    cm=lambda r,s:sum(w*c[r]*c[s] for w,c in by_size)-nclades(n,r)*nclades(n,s)
    for i,j in coords:
        assert mean[i,j]==p(i,j)*nclades(n,i+j)
    for a,b in combinations_with_replacement(coords,2):
        if sum(a)>sum(b):a,b=b,a
        i,j=a;k,l=b;r=i+j;s=k+l
        actual=sum(w*c[a]*c[b] for w,c in obs)-mean[a]*mean[b]
        if a==b:
            predicted=p(i,j)*(1-p(i,j))*nclades(n,r)+p(i,j)**2*cm(r,r)
        elif r==s:
            predicted=p(i,j)*p(k,l)*(cm(r,r)-nclades(n,r))
        else:
            predicted=p(i,j)*p(k,l)*(cm(r,s)+nclades(n,s)*(nclades(k,r)+nclades(l,r)-nclades(s,r)))
        assert predicted==actual,(n,a,b,predicted,actual)
    if n>=4:
        expected=closed(n)
        for index,v in enumerate(expected):
            exact=sum(mean[i,j]*tolls(i,j,n)[index] for i,j in coords)
            assert exact==v,(n,index,exact,v)
for n in range(2,13): check(n)
print('All daughter covariance coordinates n=2..12 and six corrected Table 2 means n=4..12 verified.')
