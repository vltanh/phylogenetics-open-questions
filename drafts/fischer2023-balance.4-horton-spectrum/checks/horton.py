"""Exact-arithmetic Horton spectrum, finite moment and extremum checks."""
from fractions import Fraction as F
from functools import cache
from math import comb
from itertools import product

@cache
def trees(n):
    if n==1: return ((),)
    answer=[]
    for i in range(1,n//2+1):
        for a in trees(i):
            for b in trees(n-i):
                if i<n-i or a<=b: answer.append((a,b))
    return tuple(answer)

@cache
def info(t):
    if not t:return (1,1,(0,1),1,F(1))
    a,b=t;i,r,s,op,yp=info(a);j,k,z,oq,yq=info(b)
    order=max(r,k)+int(r==k); spec=[0]*(order+1)
    for spec0 in [s,z]:
        for l in range(1,len(spec0)):spec[l]+=spec0[l]
    if r==k:spec[order]+=1
    mult=1+(a!=b)
    return (i+j,order,tuple(spec),mult*op*oq,mult*yp*yq/(i+j-1))

def score(profile,w):
    return sum(q*w(i) for i,q in enumerate(profile) if i>=2)

zero=(F(0),)*3
one=(F(1),F(0),F(0))
def jet(w):return (F(1),w,w*w)
def add(a,b):return tuple(x+y for x,y in zip(a,b))
def scale(a,x):return tuple(y*x for y in a)
def mul(a,b):return (a[0]*b[0],a[1]*b[0]+a[0]*b[1],a[2]*b[0]+2*a[1]*b[1]+a[0]*b[2])
def conv(a,b,n):
    out=zero
    for i in range(1,n):out=add(out,mul(a[i],b[n-i]))
    return out

def moments(N,w,model):
    previous=[zero]*(N+1);previous[1]=one
    total=previous[:]
    for j in range(2,N.bit_length()+1):
        this=[zero]*(N+1)
        for n in range(2,N+1):
            pair=conv(previous,previous,n)
            mixed=conv(total,this,n)
            if model=='shape':
                if n%2==0:
                    v,x,y=previous[n//2];pair=add(pair,(v,2*x,4*y))
                pair=scale(pair,F(1,2))
            else:mixed=scale(mixed,2)
            val=add(mul(jet(w(j)),pair),mixed)
            this[n]=scale(val,F(1,n-1)) if model=='yule' else val
        total=[add(a,b) for a,b in zip(total,this)]
        previous=this
    return total

def opt(N,w,maximize):
    best=max if maximize else min
    row={}
    for j in reversed(range(1,N.bit_length()+1)):
        result={}
        acc=None
        for s in range(1,(N>>(j-1))+1):
            if s>1 and s%2==0:
                x=row[s//2];acc=x if acc is None else best(acc,x)
            result[s]=(w(j)*s if j>1 else 0)+(acc if s>1 else 0)
        row=result
    return row[N]

def check():
    tests=[lambda i:F(1),lambda i:F(i%2),lambda i:F(1-i%2),lambda i:F(i-3,3),lambda i:F(2**i)]
    N=15
    for w in tests:
        tables={m:moments(N,w,m) for m in ['yule','pda','shape']}
        for n in range(1,N+1):
            empirical={m:zero for m in tables};values=[]
            for t in trees(n):
                _,_,spec,plane,yule=info(t)
                a=score(spec,w);values.append(a)
                for m,p in [('yule',yule),('pda',plane),('shape',1)]:
                    empirical[m]=add(empirical[m],scale(jet(a),p))
            for m,tab in tables.items(): assert empirical[m]==tab[n],(m,n)
            assert min(values)==opt(n,w,False) and max(values)==opt(n,w,True)
    for mask in product([0,1],repeat=4):
        w=lambda i:mask[i-2] if 2<=i<=5 else 0
        for h in [2,3,4]:
            vals=[score(info(t)[2],w) for t in trees(2**h)]
            assert (vals.count(max(vals))==1)==bool(w(h) or w(h+1))
        for n in range(4,15):
            vs=[score(info(t)[2],w) for t in trees(n)]
            assert (vs.count(min(vs))==1)==bool(w(2) or w(3))
    print('Five rational weight systems on every rooted unordered binary shape through 15 leaves; all three model moments and both signed extrema.')
    print('All 16 local support masks, perfect-tree uniqueness at 4, 8 and 16 leaves, and caterpillar minima on 4 to 14 leaves.')
if __name__=='__main__':check()
