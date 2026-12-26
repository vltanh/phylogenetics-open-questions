#!/usr/bin/env python3
"""Exact checks of circulation coordinates, buffered replacements and finite mass algebra.
These checks do not simulate a CTMC or claim to prove the all-size theorem.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from math import comb
import json, random


def words(q, k):
    return list(product(range(q), repeat=k))


def spectrum(word, k):
    return Counter(tuple(word[j:j+k]) for j in range(len(word)-k+1))


def graph(q, k):
    V, E = words(q,k-1), words(q,k)
    root = (0,)*(k-1)
    tree = {v+(0,) for v in V if v != root}
    free = [e for e in E if e not in tree]
    return V,E,root,tree,free


def depth(v):
    n=0
    for x in reversed(v):
        if x: break
        n += 1
    return len(v)-n


def lift(q,k,z):
    V,E,root,tree,free=graph(q,k)
    h={e:int(z.get(e,0)) for e in E}
    for v in sorted((v for v in V if v != root), key=depth, reverse=True):
        e=v+(0,)
        incoming=sum(h[f] for f in E if f[1:]==v)
        outgoing=sum(h[f] for f in E if f[:-1]==v and f!=e)
        h[e]=incoming-outgoing
    assert all(sum(h[e] for e in E if e[:-1]==v)==sum(h[e] for e in E if e[1:]==v) for v in V)
    return h


def euler_word(q,k,c):
    V,E,root,tree,free=graph(q,k)
    adj=defaultdict(list)
    for e in E:
        assert c[e]>=0
        adj[e[:-1]] += [e]*c[e]
    vstack=[root]; estack=[]; reverse=[]
    while vstack:
        v=vstack[-1]
        if adj[v]:
            e=adj[v].pop(); estack.append(e); vstack.append(e[1:])
        else:
            vstack.pop()
            if estack: reverse.append(estack.pop())
    path=list(reversed(reverse))
    assert len(path)==sum(c.values())
    out=tuple(e[-1] for e in path)
    full=root+out
    assert spectrum(full,k)==Counter({e:n for e,n in c.items() if n})
    assert full[-(k-1):]==root if k>1 else True
    return out


def check_circulations():
    rng=random.Random(22061129)
    out={'graphs':0,'basis_witnesses':0,'context_replacements':0,'reconstructions':0,'shorter_spectra':0}
    for q,k in [(2,j) for j in range(1,6)]+[(3,j) for j in range(1,4)]:
        V,E,root,tree,free=graph(q,k)
        assert len(free)==q**k-q**(k-1)+1
        assert len(tree)==len(V)-1
        out['graphs']+=1
        for e in free:
            h=lift(q,k,{e:1})
            N=1+max(map(abs,h.values()))
            c={f:N for f in E}; cp={f:N+h[f] for f in E}
            u=euler_word(q,k,c); up=euler_word(q,k,cp)
            out['basis_witnesses']+=1
            marker=(0,)*(k+2)
            for trial in range(8):
                before=tuple(rng.randrange(q) for _ in range(rng.randrange(2*k+3)))
                after=tuple(rng.randrange(q) for _ in range(rng.randrange(2*k+3)))
                x=before+marker+u+marker+after
                xp=before+marker+up+marker+after
                cx,cp_x=spectrum(x,k),spectrum(xp,k)
                assert all(cp_x[f]-cx[f]==h[f] for f in E)
                assert all(cp_x[f]-cx[f]==int(f==e) for f in free)
                out['context_replacements']+=1
            full=marker+u+marker
            ck=spectrum(full,k)
            for j in range(1,k):
                cj=Counter()
                for f,n in ck.items(): cj[f[:j]]+=n
                for pos in range(len(full)-k+1,len(full)-j+1): cj[full[pos:pos+j]]+=1
                assert cj==spectrum(full,j)
                out['shorter_spectra']+=1
        for trial in range(30):
            middle=tuple(rng.randrange(q) for _ in range(rng.randrange(1,40)))
            full=root+middle+root
            c=spectrum(full,k)
            h=lift(q,k,{e:c[e] for e in free})
            assert h=={e:c[e] for e in E}
            out['reconstructions']+=1
    return out


def check_binomial():
    cases=ratios=0
    for n in range(1,129):
        p=[F(comb(n,j),2**n) for j in range(n+1)]
        assert sum(p)==1
        assert sum(F(j)*p[j] for j in range(n+1))==F(n,2)
        assert sum((F(j)-F(n,2))**2*p[j] for j in range(n+1))==F(n,4)
        mode=p[n//2]
        assert 36*n*mode**2>=1
        for j in range(n+1):
            assert p[j]<=mode
            if j<n: assert p[j+1]*(j+1)==p[j]*(n-j)
            cases+=1
        for r in range(n//8+1):
            lower=F(1)
            for j in range(1,r+1): lower*=1-F(4*j,n)
            assert p[n//2+r]/mode>=lower
            ratios+=1
    return {'binomial_coordinates':cases,'ratio_products':ratios}


def check_finite_probability():
    rng=random.Random(271828)
    tests=0
    for n in range(2,18):
        for _ in range(20):
            a=[rng.randint(1,20) for _ in range(n)]; b=[rng.randint(1,20) for _ in range(n)]
            p=[F(x,sum(a)) for x in a]; q=[F(x,sum(b)) for x in b]
            t=[F(rng.randrange(11),10) for _ in range(n)]
            overlap=sum(min(x,y) for x,y in zip(p,q))
            err=sum(x*u+y*(1-u) for x,y,u in zip(p,q,t))
            assert overlap<=err
            x=[F(rng.randint(-10,10)) for _ in range(n)]
            mean=sum(w*v for w,v in zip(p,x))
            sq=sum(w*v*v for w,v in zip(p,x))
            assert mean*mean<=sq
            # Repeated atom slots explicitly exercise the overlap-safe extraction budget.
            slots=[rng.randrange(n) for _ in range(2*n)]
            eta=min(p[j] for j in slots)
            alpha=eta/F(4*n)
            extracted=[alpha*slots.count(j) for j in range(n)]
            residual=[p[j]-extracted[j] for j in range(n)]
            assert all(z>=0 for z in residual)
            assert sum(residual)+2*n*alpha==1
            assert all(residual[j]+extracted[j]==p[j] for j in range(n))
            tests+=1
    return {'finite_mass_cases':tests}


def main():
    result={**check_circulations(),**check_binomial(),**check_finite_probability()}
    print(json.dumps({'status':'PASS','checks':result},indent=2))

if __name__=='__main__': main()
