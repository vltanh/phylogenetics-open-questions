"""Exact checks on full unordered tree-shape distributions at rational beta."""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from math import comb

@cache
def trees(n):
    if n==1:return ((),)
    return tuple((a,b) for i in range(1,n//2+1) for a in trees(i) for b in trees(n-i)
                 if i<n-i or a<=b)

@cache
def counts(t):
    if not t:return 1,0,0,0
    i,m,x,s=counts(t[0]);j,l,y,r=counts(t[1]);n=i+j
    return n,m+l+(n==4),x+y+(i==j==2),s+r+n


def weights(N,beta):
    a=[Q(0),Q(1)]
    for i in range(1,N):
        a.append(a[-1]*(i+beta+1)/(i+1))
    probs={}
    for n in range(2,N+1):
        raw=[a[i]*a[n-i] for i in range(1,n)]
        probs[n]=[v/sum(raw) for v in raw]
    return probs


def check(beta,N=14):
    q=weights(N,beta)
    p=3*(beta+2)/(7*beta+18)
    assert p==q[4][1]
    @cache
    def mass(t):
        if not t:return Q(1)
        a,b=t
        i=counts(a)[0];n=counts(t)[0]
        return (1+(a!=b))*q[n][i-1]*mass(a)*mass(b)
    laws={};means={};vars_={}
    for n in range(1,N+1):
        if n<4:laws[n]=Counter({0:1})
        elif n==4:laws[n]=Counter({1:1})
        else:
            out=Counter()
            for i,pi in enumerate(q[n],1):
                for a,pa in laws[i].items():
                    for b,pb in laws[n-i].items():
                        out[a+b]+=pi*pa*pb
            laws[n]=out
        for lam,eta in [(0,0),(1,0),(0,Q(1,2)),(Q(2,3),Q(4,5))]:
            key=(n,lam,eta)
            cond=[]
            for i,pi in enumerate(q.get(n,[]),1):
                j=n-i
                toll=-n+lam*(i==j==2)+eta*(n==4)
                cond.append((pi,means[i,lam,eta]+means[j,lam,eta]+toll,vars_[i,lam,eta]+vars_[j,lam,eta]))
            m=sum(prob*x for prob,x,v in cond)
            means[key]=m
            vars_[key]=sum(prob*(v+(x-m)**2) for prob,x,v in cond)
        joint=Counter(); scores=Counter()
        vals={k:[] for k in means if k[0]==n}
        for t in trees(n):
            prob=mass(t);_,m,b,s=counts(t)
            joint[m,b]+=prob
            for k in vals:
                _,lam,eta=k;value=-s+lam*b+eta*m
                vals[k].append(value);scores[k]+=prob*value
        assert sum(joint.values())==1
        for m,pm in laws[n].items():
            assert pm==sum(prob for (k,_),prob in joint.items() if k==m)
            for x in range(m+1):
                assert joint[m,x]==pm*comb(m,x)*p**x*(1-p)**(m-x)
        for k,vs in vals.items():
            assert scores[k]==means[k]
            assert sum(mass(t)*(v-scores[k])**2 for t,v in zip(trees(n),vs))==vars_[k]
            assert vs.count(min(vs))==1
            if n&(n-1)==0: assert vs.count(max(vs))==1
    return len(trees(N))

if __name__=='__main__':
    for beta in [Q(-39,20),Q(-3,2),Q(-1),Q(-1,2),Q(0),Q(2),Q(25)]:
        n=check(beta);print('beta',beta,'verified through 14 leaves,',n,'unordered shapes at final size')
