#!/usr/bin/env python3
"""Independent labelled-gene-partition oracle; no Lean invocation.

The exact rational tests use the literal 15-state coalescent resolvent, not the
three-versus-sixty bound used in the paper. Floating-point rows are labelled
supplementary; certify.py supplies a separate rational interval witness.
"""
from fractions import Fraction as F
from itertools import combinations, product, permutations
from functools import lru_cache
from math import exp, log
import numpy as np

def all_parts(part=(1,2,4,8)):
    seen={part};todo=[part]
    while todo:
        p=todo.pop()
        for a,b in combinations(p,2):
            q=tuple(sorted((set(p)-{a,b})|{a|b}))
            if q not in seen:seen.add(q);todo.append(q)
    return tuple(sorted(seen,key=lambda p:(len(p),p)))
PARTS=all_parts();INDEX={p:i for i,p in enumerate(PARTS)}
CHARS=tuple(g+(g[0]^g[1]^g[2],) for g in product(range(4),repeat=3))
PATTERNS=tuple(product(range(4),repeat=4))
SIGNS=np.array([[(-1)**(sum((g&x).bit_count() for g,x in zip(chars,pattern))%2)
                  for chars in CHARS] for pattern in PATTERNS])
def charge(mask,g):
    h=0
    for i in range(4):
        if mask>>i&1:h^=g[i]
    return h
def children(p,pops):
    return tuple(INDEX[tuple(sorted((set(p)-{a,b})|{a|b}))]
         for a,b in combinations(p,2) if any((a|b)&pop==(a|b) for pop in pops))

def root_values(g,nu,lam=F(1)):
    vals=[]
    for p in PARTS:
        w=sum(charge(x,g)!=0 for x in p)
        if len(p)==1:vals.append(F(1));continue
        kids=children(p,(15,))
        vals.append(lam*sum(vals[j] for j in kids)/(lam*len(kids)+nu*w))
    return vals

def phase_values(g,nu,lam,r,pops,future):
    vals=[]
    for i,p in enumerate(PARTS):
        w=sum(charge(x,g)!=0 for x in p)
        kids=children(p,pops)
        vals.append((r*future[i]+lam*sum(vals[j] for j in kids))/(r+lam*len(kids)+nu*w))
    return vals

def prior_coefficients(beta,nu,shape='a',lam=F(1)):
    result=[]
    for g in CHARS:
        root=root_values(g,nu,lam)
        phase2=phase_values(g,nu,lam,2*beta,(1,14) if shape=='a' else (3,12),root)
        if shape=='a':
            phase1=phase_values(g,nu,lam,3*beta,(1,2,12),phase2)
        else:
            first=phase_values(g,nu,lam,3*beta,(1,2,12),phase2)
            second=phase_values(g,nu,lam,3*beta,(3,4,8),phase2)
            phase1=[(a+b)/2 for a,b in zip(first,second)]
        result.append(4*beta/(4*beta+nu*sum(x!=0 for x in g))*phase1[-1])
    return result

def prior_probs(beta,nu,shape='a'):
    cf=prior_coefficients(beta,nu,shape)
    return SIGNS@np.array([float(x) for x in cf])/256

def rootings():
    seen=set();out=[]
    for perm in permutations(range(4)):
        a,b,c,d=perm
        key=('a',a,b,tuple(sorted((c,d))))
        if key not in seen:
            seen.add(key);out.append(('a',perm,tuple(sorted((tuple(sorted((a,b))),tuple(sorted((c,d))))))))
        key=('s',tuple(sorted((tuple(sorted((a,b))),tuple(sorted((c,d)))))))
        if key not in seen:
            seen.add(key);out.append(('s',perm,key[1]))
    return out
ROOTINGS=rootings()

def permuted_prob(probs,perm):
    index={x:i for i,x in enumerate(PATTERNS)}
    return np.array([probs[index[tuple(pattern[i] for i in perm)]] for pattern in PATTERNS])

def true_coeffs(T,eta,nu,lam=1.):
    from scipy.linalg import expm
    cf=[]
    for g in CHARS:
        root=np.array(root_values(g,nu,lam),dtype=float)
        Q=np.zeros((15,15))
        for i,p in enumerate(PARTS):
            kids=children(p,(3,12));w=sum(charge(x,g)!=0 for x in p)
            Q[i,i]=-lam*len(kids)-nu*w
            for j in kids:Q[i,j]+=lam
        cf.append(exp(-nu*sum(x!=0 for x in g)*(T-eta))*(expm(Q*eta)@root)[-1])
    return np.array(cf)

def beta_empirical(coeffs,nu_infer,R):
    # Pair distances are calculated analytically from Fourier coefficients;
    # this avoids cancellation when R is large.
    pairs=[]
    for i,j in combinations(range(4),2):
        g=tuple(1 if t in (i,j) else 0 for t in range(4))
        pairbase=coeffs[CHARS.index(g)]
        extra=R*((i in (0,2))+(j in (0,2)))
        pairs.append((-log(pairbase)+extra)/(2*nu_infer))
    a=sorted(pairs)
    bs=3/(a[0]+a[1]+sum(a[2:])/2)
    ba=3/(a[0]+sum(a[1:3])/2+2*sum(a[3:])/3)
    ba_printed=3/(a[0]+sum(a[1:3])/2+2*sum(a[2:])/3)
    return bs,ba,ba_printed

def numerical_witnesses():
    T=1.; eta=.5; nu_true=.002; nu_infer=.002
    cf=true_coeffs(T,eta,nu_true)
    rows=[]
    for R in [0,.001,.002,.005,.01,.02,.05,.1,.2,1,4,16,64]:
        actual=cf*np.array([exp(-R*((g[0]!=0)+(g[2]!=0))) for g in CHARS])
        p=SIGNS@actual/256
        bs,ba,bap=beta_empirical(cf,nu_infer,R)
        assert abs(sum(p)-1)<1e-12 and min(p)>0
        for convention,beta_a in [('age_recipe',ba),('printed',bap)]:
            psa=prior_probs(beta_a,nu_infer,'a'); pss=prior_probs(bs,nu_infer,'s')
            bysplit={}
            for shape,perm,split in ROOTINGS:
                q=permuted_prob(psa if shape=='a' else pss,perm)
                assert min(q)>0 and abs(sum(q)-1)<1e-12
                score=float(sum(p*np.log(q)))
                bysplit[split]=max(bysplit.get(split,-1e100),score)
            best=max(bysplit,key=bysplit.get)
            vals=sorted(bysplit.values(),reverse=True)
            rows.append(dict(R=R,convention=convention,beta_s=bs,beta_a=beta_a,
                winner=best,gap=vals[0]-vals[1],scores={str(k):v for k,v in bysplit.items()}))
    return rows

def exact_checks():
    settings=0; coefficients=0; patterns=0
    for beta,nu,lam in product([F(1,100),F(1,10000)],[F(1,2),F(1,4)],[F(1),F(2)]):
        for shape in ['a','s']:
            cf=prior_coefficients(beta,nu,shape,lam)
            a=2*lam/(nu*(lam+2*nu))
            for g,c in zip(CHARS,cf):
                pure=(g==(0,0,0,0))
                oncd=(g[0]==g[1]==0 and g[2]==g[3]!=0)
                onab=(g[2]==g[3]==0 and g[0]==g[1]!=0)
                lead=int(pure)+a*beta*(int(oncd) if shape=='a' else F(int(oncd)+int(onab),2))
                assert 0<=c<=1
                assert abs(c-lead)<=4*beta*beta/(nu*nu)
                if shape=='a':
                    if oncd: assert c==lam/(lam+2*nu)*4*beta/(4*beta+2*nu)
                    elif not pure: assert c<=3*(beta/nu)**2
                coefficients+=1
            probabilities=[]
            for pattern,signs in zip(PATTERNS,SIGNS):
                p=sum(int(s)*c for s,c in zip(signs,cf))/256
                assert p>0
                S=lambda i,j: 3 if pattern[i]==pattern[j] else -1
                statistic=S(2,3) if shape=='a' else F(S(0,1)+S(2,3),2)
                assert abs(256*p-(1+a*beta*statistic))<=192*(beta/nu)**2
                probabilities.append(p); patterns+=1
            assert sum(probabilities)==1
            settings+=1
    assert len(PARTS)==15 and len(CHARS)==64 and len(ROOTINGS)==15
    # A wholly rational conservative-threshold certificate (R=4096).
    kappa0=F(250,251); kappa_lower=F(249,251); R=4096
    assert R>=64
    assert 8192 <= 3*kappa0*kappa_lower*R
    assert F(1,1+R)<=kappa_lower/8
    return dict(settings=settings,coefficients=coefficients,patterns=patterns,
                partitions=len(PARTS),rooted_candidates=len(ROOTINGS),
                conservative_witness=dict(R=R,kappa_lower=str(kappa_lower)))

if __name__=='__main__':
    import json
    from pathlib import Path
    result=dict(exact=exact_checks(),numerical_supplement=numerical_witnesses(),
                parameters=dict(T=1,eta=.5,lambda_=1,nu_true=.002,nu_inference=.002),
                lean_compiled=False)
    out=Path(__file__).with_name('results.json')
    out.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result['exact'],indent=2))
    print('Supplementary numerical rows:',len(result['numerical_supplement']))
