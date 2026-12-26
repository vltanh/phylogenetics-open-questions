#!/usr/bin/env python3
"""Independent finite oracles and rational logarithm certificates.

Run from any directory. No Lean compilation is performed.
"""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import importlib.util
import json
import math
import sys

ROOT = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location("missing_gg", ROOT/"code/missing_gg.py")
gg = importlib.util.module_from_spec(spec)
spec.loader.exec_module(gg)


def leaf_law(tree, root):
    """Independent oracle: enumerate every state at every tree vertex."""
    names, edges = [], []
    def scan(t):
        ix = len(names)
        names.append(t if isinstance(t,str) else None)
        if not isinstance(t,str):
            l,pl,r,pr=t
            il,ir=scan(l),scan(r)
            edges.extend([(ix,il,pl),(ix,ir,pr)])
        return ix
    rid=scan(tree)
    tips=[(i,t) for i,t in enumerate(names) if t is not None]
    law=defaultdict(F)
    for states in product(range(len(root)),repeat=len(names)):
        mass=root[states[rid]]
        for a,b,p in edges:
            mass*=p[states[a]][states[b]]
        law[tuple(states[i] for i,t in tips)]+=mass
    assert sum(law.values())==1
    return [t for i,t in tips],dict(law)


def brute_presence(names,law,evidence,counted,k):
    out=[F(0)]*(1<<k)
    z=F(0)
    for states,w in law.items():
        if any(not(evidence.get(t,(1<<k)-1)&(1<<a)) for t,a in zip(names,states)):
            continue
        mask=0
        for t,a in zip(names,states):
            if t in counted: mask|=1<<a
        out[mask]+=w
        z+=w
    return [x/z for x in out]


def check_presence():
    cases=0
    for k in (2,4):
        a,b,c=(gg.equal_input(k,F(1,3)),gg.equal_input(k,F(2,3)),gg.equal_input(k,F(3,4)))
        # Internal/terminal edge lengths differ. This oracle sums internal states.
        tree=(("a",a,"b",b),c,"c",a)
        root=[F(i+1,k*(k+1)//2) for i in range(k)]
        names,law=leaf_law(tree,root)
        masks=[1<<j for j in range(k)]+[(1<<k)-1]
        if k==4:masks.append(3)
        for ms in product(masks,repeat=3):
            evidence=dict(zip(names,ms))
            for cs in range(8):
                counted={names[j] for j in range(3) if cs&(1<<j)}
                got=gg.presence_probabilities(tree,root,evidence,counted)
                want=brute_presence(names,law,evidence,counted,k)
                assert got==want
                cases+=1
    return cases


def brute_count(ps):
    out=[F(0)]*(len(ps)+1)
    for bits in product((0,1),repeat=len(ps)):
        w=F(1)
        for b,p in zip(bits,ps):w*=p if b else 1-p
        out[sum(bits)]+=w
    return out


def check_counts():
    cases=0
    for n in range(7):
        for ps in product((F(0),F(1,2),F(1)),repeat=n):
            assert gg.poisson_binomial(ps)==brute_count(ps)
            cases+=1
    for n in range(1,9):
        ps=[F(i+1,n+2) for i in range(n)]
        assert gg.poisson_binomial(ps)==brute_count(ps)
        cases+=1
    return cases


def histogram_law(draws,weights):
    """Independent full categorical enumeration, mixing only after the product."""
    law=defaultdict(F)
    for draw,w in zip(draws,weights):
        b=len(draw[0])
        for labels in product(range(b),repeat=len(draw)):
            prob=w
            for s,j in enumerate(labels):prob*=draw[s][j]
            hist=tuple(labels.count(j) for j in range(b))
            law[hist]+=prob
    assert sum(law.values())==1
    return law


def direct_loss(x,a,epsilon,scale):
    ans=0.0
    for u,v in zip(x,a):
        u,v=u+epsilon,v+epsilon
        if u==0:continue
        if v==0:return float('inf')
        ans+=float(u)*math.log(float(u/v))
    return float(scale)*ans


def check_score():
    weights=[F(1,3),F(2,3)]
    predictive=[[[F(1,2),F(1,3),F(1,6)],[F(1,4),F(1,4),F(1,2)]],
                [[F(1,5),F(3,5),F(1,5)],[F(3,5),F(1,5),F(1,5)]]]
    completion=[[[F(1),F(0),F(0)],[F(1,2),F(0),F(1,2)]],
                [[F(1,3),F(1,3),F(1,3)],[F(0),F(1,3),F(2,3)]]]
    pl,cl=histogram_law(predictive,weights),histogram_law(completion,weights)
    cases=0
    for eps in (F(0),F(1,3)):
        for phi in (F(1,2),F(1),F(3)):
            scale=F(2) if eps==0 else F(4,3)
            got=gg.augmented_score(weights,predictive,completion,phi,eps,scale)
            action=got['action']
            direct=sum(float(w)*direct_loss(x,action,eps,scale) for x,w in pl.items())
            direct+=float(phi)*sum(float(w)*direct_loss(y,action,eps,scale) for y,w in cl.items())
            assert abs(direct-got['score'])<2e-12
            assert got['completion_penalty']>0
            for i in range(9):
                for j in range(9-i):
                    a=[F(i,4),F(j,4),F(8-i-j,4)]
                    risk=sum(float(w)*direct_loss(x,a,eps,scale) for x,w in pl.items())
                    risk+=float(phi)*sum(float(w)*direct_loss(y,a,eps,scale) for y,w in cl.items())
                    assert risk+1e-11>=got['score']
                    cases+=1
    # Shared-parameter dependence: the center count has mass zero, not 1/2.
    true=[(a+b)/2 for a,b in zip(gg.poisson_binomial([F(0),F(0)]),
                                gg.poisson_binomial([F(1),F(1)]))]
    false=gg.poisson_binomial([F(1,2),F(1,2)])
    assert true==[F(1,2),F(0),F(1,2)] and false==[F(1,4),F(1,2),F(1,4)]
    return cases


def log_rational_bounds(q,terms=8):
    """Atanh series with the conservative remainder used by Mathlib.

    Uses exact rational arithmetic, NOT math.log, to certify the endpoints.
    For |z|<1, |log((1+z)/(1-z))-2 sum_{i<N}z^(2i+1)/(2i+1)|
      <= 2 |z|^(2N+1)/(1-z*z).
    """
    if q<=0:raise ValueError('positive argument required')
    def small(x):
        z=(x-1)/(x+1)
        a=2*sum((z**(2*i+1)/F(2*i+1) for i in range(terms)),F(0))
        e=2*abs(z)**(2*terms+1)/(1-z*z)
        return a-e,a+e
    r,k=q,0
    while r<1:r*=2;k-=1
    while r>=2:r/=2;k+=1
    lo,hi=small(r)
    l2,u2=small(F(2))
    if k>=0:return lo+k*l2,hi+k*u2
    return lo+k*u2,hi+k*l2


def plus(*intervals):
    return sum((x[0] for x in intervals),F(0)),sum((x[1] for x in intervals),F(0))


def times(c,interval):
    return (c*interval[0],c*interval[1]) if c>=0 else (c*interval[1],c*interval[0])


def h_bounds(q):
    return (F(0),F(0)) if q==0 else times(q,log_rational_bounds(q))


def witness_bounds(d,c,eps):
    one=plus(h_bounds(1+eps),times(14,h_bounds(eps)))
    action=plus(h_bounds(5*d/8+eps),times(3,h_bounds(d/8+eps)),
                times(3,h_bounds((1-d)/4+eps)),times(3,h_bounds((1-d)/12+eps)),
                times(5,h_bounds(eps)))
    comp=plus(h_bounds(d+eps),times(3,h_bounds((1-d)/3+eps)),times(11,h_bounds(eps)))
    return times(c,plus(times(2,one),times(-2,action))),times(c,plus(one,comp,times(-2,action)))


def check_witness():
    rows=[]
    for eps,c in ((F(0),F(2)),(F(1,15),F(1))):
        bounds=[]
        for r in (F(1,10),F(3,5)):
            d=(1+3*r*r)/4
            full,frac=witness_bounds(d,c,eps)
            calc=gg.two_taxon_example(r,[{'a':1}],epsilon=eps,scale=c)
            assert float(full[0])<=calc['score']<=float(full[1])
            assert float(frac[0])<=calc['fractional_score']<=float(frac[1])
            rows.append({'epsilon':str(eps),'scale':str(c),'fidelity':str(r),
                         'augmented_interval':[float(x) for x in full],
                         'fractional_interval':[float(x) for x in frac]})
            bounds.append((full,frac))
        assert bounds[0][0][0]>bounds[1][0][1]+(F(1,10) if eps==0 else F(3,50))
        assert bounds[1][1][0]>bounds[0][1][1]+(F(1,5) if eps==0 else F(3,50))
    # Both trees have exactly the same observed law when only taxon a is seen.
    curves=[]
    for r in (F(1,10),F(3,5)):
        p=gg.equal_input(4,r); tree=('a',p,'b',p); root=[F(1,4)]*4
        observed=gg.presence_probabilities(tree,root,counted={'a'})
        assert observed==[F(1,4) if j in (1,2,4,8) else F(0) for j in range(16)]
        curves.append(gg.masked_score([F(1)],[[observed[1:]]],[0])['score'])
        empty=gg.presence_probabilities(tree,root,counted=set())
        assert empty==[F(1)]+[F(0)]*15
        noinfo=gg.masked_score([F(1)],[[[F(1)]]],[0])
        assert noinfo['score']==0
    assert curves[0]==curves[1]
    return rows


def lean_rat(q):
    if q.denominator==1:return str(q.numerator)
    return f'({q.numerator}/{q.denominator} : ℝ)'


def write_witness_lean():
    """Regenerate small, independent kernel-readable rational certificates."""
    args=set()
    for eps in (F(0),F(1,15)):
        args.update([eps,1+eps])
        for d in (F(103,400),F(13,25)):
            args.update([5*d/8+eps,d/8+eps,(1-d)/4+eps,(1-d)/12+eps,
                         d+eps,(1-d)/3+eps])
    args=sorted(x for x in args if x not in (0,1))
    lines=['module','','public import MissingGG.LogBounds','','@[expose] public section',
           'namespace MissingGG','','-- Generated from exact rational series/remainder arithmetic.',
           '-- These proofs do not call floating-point computation or native_decide.','']
    den=10**6
    for i,q in enumerate(args):
        lo,hi=log_rational_bounds(q)
        low=F((lo*den).numerator//(lo*den).denominator,den)
        up=F(-((-hi*den).numerator//(-hi*den).denominator),den)
        r,k=q,0
        while r<1:r*=2;k+=1
        assert 1<=r<2 and k>=0
        lines+= [f'theorem witness_log_{i} : {lean_rat(low)} ≤ Real.log {lean_rat(q)} ∧',
                 f'    Real.log {lean_rat(q)} ≤ {lean_rat(up)} := by',
                 f'  have hb := log_reduction_bounds {lean_rat(r)} (by norm_num) {k} 8',
                 '  norm_num [logApprox, logError, Finset.sum_range_succ] at hb',
                 '  constructor <;> linarith','']
    for nm,eps,c,margin1,margin2 in [('raw',F(0),F(2),F(1,10),F(1,5)),
                                   ('phycas',F(1,15),F(1),F(3,50),F(3,50))]:
        lines +=[f'theorem {nm}_ranking_reversal :',
                 f'    jcFullScore (13/25) {lean_rat(c)} {lean_rat(eps)} + {lean_rat(margin1)} <',
                 f'      jcFullScore (103/400) {lean_rat(c)} {lean_rat(eps)} ∧',
                 f'    jcFractionalScore (103/400) {lean_rat(c)} {lean_rat(eps)} + {lean_rat(margin2)} <',
                 f'      jcFractionalScore (13/25) {lean_rat(c)} {lean_rat(eps)} := by']
        lines += [f'  have h{i} := witness_log_{i}' for i in range(len(args))]
        lines += ['  constructor <;>',
                  '    norm_num [jcFullScore, jcFractionalScore, oneHotEntropy,',
                  '      jcActionEntropy, jcCompletionEntropy, h] <;> linarith','']
    lines += ['end MissingGG','']
    (ROOT/'lean/MissingGG/Witness.lean').write_text('\n'.join(lines))
    return len(args)


def check_interface():
    cases=0
    for r in (F(1,10),F(3,5)):
        p=gg.equal_input(4,r)
        models=[(("a",p,"b",p),[F(1,4)]*4)]
        for convention in ('raw','phycas'):
            got=gg.phylogenetic_score([F(1)],models,[{'a':1}],convention=convention)
            want=gg.two_taxon_example(r,[{'a':1}],
                epsilon=F(0) if convention=='raw' else F(1,15),
                scale=2 if convention=='raw' else 1)
            assert abs(got['score']-want['score'])<1e-12
            cases+=1
        assert gg.phylogenetic_score([F(1)],models,[{},{}],masked=True)['score']==0
        sites=[{'a':1,'b':1},{'a':1,'b':2}]
        full=gg.phylogenetic_score([F(1)],models,sites)
        masked=gg.phylogenetic_score([F(1)],models,sites,masked=True)
        assert abs(full['score']-masked['score'])<1e-12
        assert abs(full['completion_penalty'])<1e-12
        cases+=2
    return cases


def main():
    n_presence=check_presence()
    n_count=check_counts()
    n_score=check_score()
    rows=check_witness()
    n_logs=write_witness_lean()
    n_interface=check_interface()
    result={'presence_cases':n_presence,'count_cases':n_count,'reference_risk_comparisons':n_score,
            'rational_log_certificates':n_logs,'interface_checks':n_interface,'ranking_witness':rows,
            'lean_status':'source-reviewed draft; not compiled or kernel checked'}
    (ROOT/'checks/results.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result,indent=2))


if __name__=='__main__':main()
