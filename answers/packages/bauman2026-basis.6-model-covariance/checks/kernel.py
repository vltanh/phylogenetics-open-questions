"""Exact mean/covariance and support-rank checks using plane root enumeration."""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from math import comb


def cat(n):
    return comb(2*n-2,n-1)//n if n>0 else 0


def laws(n,model):
    if model=='PDA':return [Q(cat(i)*cat(n-i),cat(n)) for i in range(1,n)]
    if model=='Yule':return [Q(1,n-1)]*(n-1)
    xs={'biased':[(Q(1,3),Q(2,3)),(Q(4,5),Q(1,3))],'endpoint':[(Q(0),Q(1))]}
    return [comb(n-2,i-1)*sum(w*x**(i-1)*(1-x)**(n-i-1) for x,w in xs[model]) for i in range(1,n)]


def events(n):
    return [(a,k-a) for k in range(2,n+1) for a in range(1,k//2+1)]


def model_rows(n,model):
    p={}
    for k in range(2,n+1):
        row=Counter()
        for i,w in enumerate(laws(k,model),1):row[tuple(sorted((i,k-i)))]+=w
        p[k]=row
    return p


def kernel(n,p):
    types=events(n)
    count=Counter({n:Q(1)})
    for k in range(n,1,-1):
        for (a,b),v in p[k].items():
            count[a]+=count[k]*v;count[b]+=count[k]*v
    mu={1:Counter()};res={}
    for k in range(2,n+1):
        mean=Counter()
        for e,v in p[k].items():
            a,b=e
            for g in types:
                mean[g]+=v*((e==g)+mu[a][g]+mu[b][g])
        mu[k]=mean
        for e in p[k]:
            a,b=e
            res[e]={g:(e==g)+mu[a][g]+mu[b][g]-mean[g] for g in types}
    c={(f,g):sum(count[sum(e)]*p[sum(e)][e]*res[e][f]*res[e][g] for e in types) for f in types for g in types}
    return mu[n],c


def rooted(e):
    a,b=e
    return (1+(a!=b))*cat(a)*cat(b)


def pda_mu(n,e):
    j=n-sum(e)+1
    return Q(j*cat(j)*rooted(e),cat(n)) if j>=1 else Q(0)


def pda_cov(n,e,f):
    j=n-sum(e)-sum(f)+2
    sep=Q(j*(j-1)*cat(j)*rooted(e)*rooted(f),cat(n)) if j>=2 else Q(0)
    u,v=pda_mu(n,e),pda_mu(n,f)
    return (e==f)*u+sep+u*sum(pda_mu(a,f) for a in e)+v*sum(pda_mu(b,e) for b in f)-u*v


@cache
def trees(n,model):
    if n==1:return [(Q(1),Counter())]
    out=[]
    for i,w in enumerate(laws(n,model),1):
        if not w:continue
        e=tuple(sorted((i,n-i)))
        for x,c in trees(i,model):
            for y,d in trees(n-i,model):
                totals=c+d
                totals[e]+=1
                out.append((w*x*y,totals))
    return out


def rank(mat):
    a=[list(row) for row in mat];r=0
    for j in range(len(a)):
        q=next((i for i in range(r,len(a)) if a[i][j]),None)
        if q is None:continue
        a[r],a[q]=a[q],a[r]
        for i in range(r+1,len(a)):
            if a[i][j]:
                factor=Q(a[i][j],a[r][j])
                a[i]=[x-factor*y for x,y in zip(a[i],a[r])]
        r+=1
    return r


def grown_law(n):
    atoms=[(Q(1,3),Q(2,3)),(Q(4,5),Q(1,3))]
    def children(t):
        if isinstance(t,Q):
            for x,w in atoms:
                yield (t*x,t*(1-x)),t*w
        else:
            a,b=t
            for u,p in children(a):yield (u,b),p
            for v,p in children(b):yield (a,v),p
    def shape(t):
        return () if isinstance(t,Q) else (shape(t[0]),shape(t[1]))
    law={Q(1):Q(1)}
    for _ in range(n-1):
        nxt=Counter()
        for t,p in law.items():
            for u,w in children(t):nxt[u]+=p*w
        law=nxt
    out=Counter()
    for t,p in law.items():out[shape(t)]+=p
    return out


@cache
def split_law(n):
    if n==1:return {():Q(1)}
    out=Counter()
    for i,w in enumerate(laws(n,'biased'),1):
        for a,p in split_law(i).items():
            for b,q in split_law(n-i).items():out[a,b]+=w*p*q
    return out


def test():
    for n in range(1,7):assert grown_law(n)==split_law(n)
    for model in ['Yule','PDA','biased','endpoint']:
        for n in range(2,9):
            ts=trees(n,model);es=events(n);mu,cv=kernel(n,model_rows(n,model))
            assert sum(w for w,t in ts)==1
            for f in es:
                assert mu[f]==sum(w*t[f] for w,t in ts)
                for g in es:
                    assert cv[f,g]==sum(w*t[f]*t[g] for w,t in ts)-mu[f]*mu[g]
                    if model=='PDA':assert cv[f,g]==pda_cov(n,f,g)
            assert rank([[cv[f,g] for g in es] for f in es])==(0 if model=='endpoint' else len(es)-n+1)
            cl=[[sum(cv[f,g] for f in es for g in es if sum(f)==i and sum(g)==j)
                 for j in range(2,n+1)] for i in range(2,n+1)]
            assert rank(cl)==(0 if model=='endpoint' else max(0,n-3))
    print('All basis cells and covariance ranks on 2..8 leaves under PDA, Yule,')
    print('a nonsymmetric two-atom splitting fraction, and a deterministic endpoint model.')


if __name__=='__main__':test()
