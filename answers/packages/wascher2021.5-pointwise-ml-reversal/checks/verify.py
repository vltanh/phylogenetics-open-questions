#!/usr/bin/env python3
"""Independent exact algebra/history checks and a numerical full-MSC experiment.

No Lean compiler is invoked. Exact checks use rational arithmetic and symbolic
identities. The final experiment independently obtains all 256 JC69 site-pattern
probabilities from a coalescent partition process and is supplementary evidence.
"""
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, exp, log
import json
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]


def transition(a, x, y):
    return (1 + 3*a)/4 if x == y else (1-a)/4


def pruning(v):
    a,b,c,d,e = v
    return sum(transition(a,x,0)*transition(b,x,0)*transition(e,x,y)*
               transition(c,y,0)*transition(d,y,0)
               for x,y in product(range(4), repeat=2))


def polynomial(v):
    a,b,c,d,e = v
    return (1 + 3*(a*b+c*d) + 3*e*(a+b)*(c+d) +
            6*e*(a*b*c+a*b*d+a*c*d+b*c*d) +
            (9+12*e)*a*b*c*d)/64


def ranked_histories(part=(1,2,4,8), history=()):
    if len(part) == 1:
        yield history
        return
    for a,b in combinations(part,2):
        nxt=tuple(sorted((set(part)-{a,b}) | {a|b}))
        yield from ranked_histories(nxt, history+((a,b),))


def populations(t,T,eta,cherries):
    if t < T-eta: return (1,2,4,8)
    if t < T: return cherries
    return (15,)


def exposure(history,times,T,eta,cherries):
    """Integrated pair-coalescence hazard at λ=1, or None if incompatible."""
    events={t:pair for t,pair in zip(times,history)}
    cuts=sorted({F(0),T-eta,T,*times})
    active={1,2,4,8}
    area=F(0)
    for left,right in zip(cuts,cuts[1:]):
        pops=populations((left+right)/2,T,eta,cherries)
        counts=[sum((a & p)==a for a in active) for p in pops]
        if sum(counts)!=len(active): return None
        area+=(right-left)*sum(comb(k,2) for k in counts)
        if right in events:
            a,b=events[right]
            pops_at=populations(right,T,eta,cherries)
            if a not in active or b not in active: return None
            if not any(((a|b)&p)==(a|b) for p in pops_at): return None
            active.remove(a); active.remove(b); active.add(a|b)
    return area


def exact_checks():
    vals=[F(1,5),F(1,2),F(4,5)]
    pruning_count=0
    for v in product(vals,repeat=5):
        p=pruning(v)
        assert p==polynomial(v)
        assert F(0)<p<=1
        assert p>=v[0]*v[1]*v[2]*v[3]*v[4]
        for r in [F(1,3),F(3,4)]:
            shifted=tuple(r*x for x in v[:4])+(v[4],)
            assert F(0)<pruning(shifted)<p
            for k in [1,2,7]: assert (pruning(shifted)/4)**k < (p/4)**k
        pruning_count+=1

    import sympy as s
    lam,t=s.symbols('lam t',positive=True)
    p0=s.exp(-6*lam*t)
    p1=s.Rational(2,3)*(s.exp(-3*lam*t)-s.exp(-6*lam*t))
    p2=s.Rational(1,5)*s.exp(-lam*t)-s.Rational(1,3)*s.exp(-3*lam*t)+s.Rational(2,15)*s.exp(-6*lam*t)
    for p,rhs in [(p0,-6*lam*p0),(p1,2*lam*p0-3*lam*p1),(p2,lam*p1-lam*p2)]:
        assert s.simplify(s.diff(p,t)-rhs)==0
    assert [p.subs(t,0) for p in [p0,p1,p2]]==[1,0,0]
    survival=s.Rational(1,5)*s.exp(-lam*t)+s.Rational(1,3)*s.exp(-3*lam*t)+s.Rational(7,15)*s.exp(-6*lam*t)
    assert s.simplify(p0+p1+p2-survival)==0

    history_count=compatible_count=0
    histories=list(ranked_histories())
    assert len(histories)==18
    for eta,delta in [(F(1,10),F(1,10)),(F(1,10),F(1,5)),(F(1,4),F(1,2))]:
        T=F(1)
        grid=[T-eta/2,T+delta-eta/2,T+delta+F(1,7),T+delta+F(2,3),T+delta+F(3,2)]
        for history in histories:
            for times in combinations(grid,3):
                true=exposure(history,times,T,eta,(3,12))
                old=exposure(history,times,T+delta,eta,(5,10))
                history_count+=1
                if old is None: continue
                assert true is not None and true>old
                mergers=[t-(T+delta-eta) for t in times if t<T+delta]
                if len(mergers)==0: gap=6*delta
                elif len(mergers)==1: gap=6*delta-2*eta+2*mergers[0]
                else:
                    assert len(mergers)==2
                    gap=6*delta-3*eta+2*mergers[0]+mergers[1]
                assert true-old==gap
                compatible_count+=1

    witnesses=[]
    for epsilon in [F(1,2),F(1,10),F(1,100)]:
        for m,S in [(1,1),(10,10000),(100,1000000)]:
            delta=epsilon/(16*m)
            nu=3*epsilon/(46*S)
            assert 0<delta<1 and nu>0
            assert nu*S*F(23,3)==epsilon/2
            assert 1-8*m*delta > 1-epsilon
            older_lower=1-nu*S*(F(23,3)+4*delta)
            assert older_lower>1-epsilon
            # exp(-x)>=1-x provides an entirely rational certificate.
            witnesses.append(dict(epsilon=str(epsilon),loci=m,sites=S,
                duration=str(delta),spectral_rate=str(nu),
                certified_gene_error_lower=str(1-8*m*delta),
                certified_sequence_error_upper=str(epsilon/2),
                certified_older_sequence_error_lower=str(older_lower)))
    return dict(exact_pruning_cases=pruning_count,
        exact_history_cases=history_count,compatible_histories=compatible_count,
        ode_equations=3,quantitative_witnesses=witnesses)


def all_partitions(part=(1,2,4,8)):
    seen={part}
    todo=[part]
    while todo:
        p=todo.pop()
        for a,b in combinations(p,2):
            q=tuple(sorted((set(p)-{a,b})|{a|b}))
            if q not in seen: seen.add(q); todo.append(q)
    return sorted(seen,key=lambda p:(len(p),p))


def xor_for(mask,characters):
    z=0
    for i,x in enumerate(characters):
        if mask>>i&1: z ^= x
    return z


def msc_site_probabilities(T,eta,cherries,nu,lam=1.0):
    """An independent Fourier dual of the finite ancestral partition process.

    At the species root a recursive exponential-waiting-time calculation is
    exact up to floating arithmetic. On the finite cherry interval expm solves
    the killed partition process. This does not use the agreement polynomial.
    """
    import numpy as np
    from scipy.linalg import expm
    parts=all_partitions()
    index={p:i for i,p in enumerate(parts)}
    n=len(parts)
    initial=index[(1,2,4,8)]
    coeff={}
    for code in product(range(4),repeat=3):
        chars=code+(code[0]^code[1]^code[2],)
        reward={p:nu*sum(xor_for(mask,chars)!=0 for mask in p) for p in parts}
        root={}
        for p in parts:
            if len(p)==1: root[p]=1.0; continue
            transitions=[tuple(sorted((set(p)-{a,b})|{a|b})) for a,b in combinations(p,2)]
            root[p]=lam*sum(root[q] for q in transitions)/(lam*len(transitions)+reward[p])
        Q=np.zeros((n,n))
        for p in parts:
            allowed=[]
            # States spanning the two populations are unreachable before the
            # root. Give them no mergers; their values cannot affect initial.
            if all(any((a&clade)==a for clade in cherries) for a in p):
                for a,b in combinations(p,2):
                    if any(((a|b)&clade)==(a|b) for clade in cherries):
                        allowed.append(tuple(sorted((set(p)-{a,b})|{a|b})))
            Q[index[p],index[p]]=-lam*len(allowed)-reward[p]
            for q in allowed: Q[index[p],index[q]]+=lam
        result=(expm(Q*eta)@np.array([root[p] for p in parts]))[initial]
        result*=exp(-reward[(1,2,4,8)]*(T-eta))
        coeff[chars]=result
    probabilities={}
    for pattern in product(range(4),repeat=4):
        total=0.0
        for chars,c in coeff.items():
            parity=sum(((g & x).bit_count()) for g,x in zip(chars,pattern))%2
            total+=(-1 if parity else 1)*c
        probabilities[pattern]=total/256
    assert abs(sum(probabilities.values())-1)<2e-13
    assert min(probabilities.values())>-2e-13
    return probabilities


def numerical_experiments():
    rows=[]
    for epsilon in [0.5,0.1,0.01]:
        delta=epsilon/16
        nu=3*epsilon/46
        p=msc_site_probabilities(1,delta,(3,12),nu)
        q=msc_site_probabilities(1+delta,delta,(5,10),nu)
        constant=[(x,)*4 for x in range(4)]
        assert all(p[x]>q[x] for x in constant)
        # Numerical ties are conservatively counted as errors.
        seq=sum(v for x,v in p.items() if q[x]>=v-1e-15)
        seq_old=sum(v for x,v in q.items() if p[x]>=v-1e-15)
        gene=exp(-3*delta)/5+exp(-5*delta)/3+7*exp(-8*delta)/15
        assert gene>1-epsilon and seq<epsilon
        assert seq<=epsilon/2+1e-12
        assert seq_old>1-epsilon
        rows.append(dict(epsilon=epsilon,gene_ml_error=gene,
            sequence_ml_error=seq,older_gene_ml_error=0.0,
            older_sequence_ml_error=seq_old,
            constant_probability=sum(p[x] for x in constant),
            min_site_probability=min(p.values())))
    return rows


if __name__=='__main__':
    result=exact_checks()
    result['supplementary_full_msc_single_site']=numerical_experiments()
    text=json.dumps(result,indent=2)+'\n'
    (ROOT/'checks/results.json').write_text(text)
    print(text)
    print('Exact algebra/history checks passed; CTMC numerical checks supplementary.')
    print('Lean compilation, kernel validation and Palomar submission were not run.')
