"""Exact local score covariances and independent finite Yule history sums."""
from fractions import Fraction as Q
from functools import cache
from math import log, pi


def toll(a,b):
    n=a+b
    if n<4:
        return Q(0),Q(0),Q(0)
    low=(n+1)//2
    i=Q(max(a,b)-low,n-1-low)
    c=Q(1) if n%2 else Q(n-1,n)
    w=c*(2 if a==b else 1)
    return c*i-Q(1,2),w*(i-Q(1,2)),w


@cache
def plane(n):
    if n==1:
        return [('o',Q(1),0,(Q(0),Q(0),Q(0),Q(0),Q(0)))]
    out=[]
    for a in range(1,n):
        g,k,w=toll(a,n-a)
        for u,pu,h,st in plane(a):
            for v,pv,H,su in plane(n-a):
                ht=1+max(h,H)
                extra=(Q(1,ht),g,k,Q(int(n>=4)),w)
                scores=tuple(x+y+z for x,y,z in zip(st,su,extra))
                out.append(('('+u+v+')',pu*pv/(n-1),ht,scores))
    return out


def entries(k):
    u=[toll(a,k-a) for a in range(1,k)]
    assert sum(t[0] for t in u)==0 and sum(t[1] for t in u)==0
    assert sum(t[2] for t in u)==(k-1 if k>=4 else 0)
    return [sum(t[i]*t[j] for t in u)/(k-1) for i,j in ((0,0),(0,1),(1,1))]


def closed(k):
    if k<4: return [Q(0)]*3
    r=k//2
    if k%2: return [Q(r+1,12*(r-1))]*3
    return [Q(r*r-r+1,12*r*(r-1)),Q((r+1)*(2*r-1),24*r*(r-1)),
            Q((2*r-1)*(r*r+4*r-3),24*r*r*(r-1))]


def check():
    for k in range(2,151):assert entries(k)==closed(k)
    for n in range(4,11):
        gen=plane(n)
        assert sum(p for _,p,h,s in gen)==1
        assert all(3 * (scores[3] + 1) >= n and scores[4] >= Q(3, 4) * scores[3]
                   for _, _, _, scores in gen)
        for ix,(a,b) in enumerate(((1,1),(1,2),(2,2))):
            brute=sum(p*s[a]*s[b] for _,p,h,s in gen)
            total=closed(n)[ix]+sum(Q(2*n,k*(k+1))*closed(k)[ix] for k in range(4,n))
            assert brute==total
        assert all(sum(p*s[j] for _,p,h,s in gen)==Q(n,2)-1 for j in (3,4))
    table={word:score[:3] for word,p,h,score in plane(7) if h==4}
    words=['(o((oo)((oo)(oo))))','(o((o(oo))(o(oo))))','((oo)(o((oo)(oo))))','((oo)((oo)(o(oo))))']
    a,b,c=([u-v for u,v in zip(table[w],table[words[0]])] for w in words[1:])
    det=sum(a[j]*(b[(j+1)%3]*c[(j+2)%3]-b[(j+2)%3]*c[(j+1)%3]) for j in range(3))
    assert det==Q(1,96)
    z2=pi*pi/6
    z3=sum(1/r**3 for r in range(1,10000))
    target=(55/27-16*log(2)/9-z2/3,2*log(2)/9-7/54+z2/6,
            74*log(2)/9-224/27+13*z2/6-z3/2)
    total=[0.,0.,0.]
    for k in range(4,10001):
        for j,v in enumerate(closed(k)):
            total[j]+=8*float(v)/(k*(k+1))
    assert max(abs(a-b) for a,b in zip(total,target))<0.0001
    print('150-leaf root covariances, all plane shapes up to 10 leaves (Yule weights),')
    print('seven-leaf affine determinant 1/96, and covariance sums through 10,000 checked.')


if __name__=='__main__':check()
