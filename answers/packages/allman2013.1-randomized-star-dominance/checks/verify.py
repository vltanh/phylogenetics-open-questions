#!/usr/bin/env python3
"""Exact and independent checks. Requires SymPy, never runs Lean.

The primary prototype uses recursive nested trees. The second implementation uses
only proper-clade bit masks and explicitly enumerates the two UPGMA steps.
"""
from fractions import Fraction as F
from itertools import combinations,permutations
from collections import defaultdict
from pathlib import Path
import json,re,math
import sympy as s
import star

TIPS=(1,2,4,8)
ALL=15
PAIR_MASKS=tuple(a|b for a,b in combinations(TIPS,2))
MASK_TREES=[frozenset((p,p|x)) for p in PAIR_MASKS for x in TIPS if not p&x]
MASK_TREES+=list(set(frozenset((p,ALL^p)) for p in PAIR_MASKS))

def masks(t):
    if isinstance(t,int):return 1<<t,[]
    a,ac=masks(t[0]);b,bc=masks(t[1])
    return a|b,ac+bc+[a|b]

def topology(t):return frozenset(c for c in masks(t)[1] if c!=ALL)

def metric(t,a):
    balanced=all(c.bit_count()==2 for c in t);out={}
    for i,j in combinations(TIPS,2):
        c=next((c for c in sorted(t,key=int.bit_count) if c&(i|j)==i|j),ALL)
        out[i,j]=F(1) if c==ALL else a if balanced or c.bit_count()==3 else F(0)
    return out

def bitmask_upgma(d):
    first=[ij for ij,z in d.items() if z==min(d.values())];out=defaultdict(F)
    for i,j in first:
        merged=i|j;parts=[merged]+[x for x in TIPS if not merged&x]
        after={}
        for A,B in combinations(parts,2):
            after[A,B]=sum((d[tuple(sorted((x,y)))] for x in TIPS if A&x
                            for y in TIPS if B&y),F())/(A.bit_count()*B.bit_count())
        second=[AB for AB,z in after.items() if z==min(after.values())]
        for A,B in second:out[frozenset((merged,A|B))]+=F(1,len(first)*len(second))
    return dict(out)

def ren(t,p):return p[t] if isinstance(t,int) else star.node(ren(t[0],p),ren(t[1],p))

def verify():
    assert len(set(MASK_TREES))==15
    mask_order=list(map(topology,star.TS));assert set(mask_order)==set(MASK_TREES)
    all_points=(F(0),F(1,6),F(1,4),F(1,3),F(5,12),F(1,2),F(7,12),F(3,5),F(2,3),F(17,24),F(3,4),F(7,8),F(1))
    cache={};kernel_checks=0
    for a in all_points:
        for g,t in enumerate(star.TS):
            d=metric(topology(t),a)
            for h,u in enumerate(star.TS):
                e=metric(topology(u),a)
                got=bitmask_upgma({ij:d[ij]+e[ij] for ij in d})
                expected=star.output(star.add(star.DS[g],star.DS[h]),a)
                assert got=={topology(v):p for v,p in expected.items()}
                assert sum(got.values())==1 and min(got.values())>0
                cache[a,g,h]=expected;kernel_checks+=1
    # Compare each balanced output before taking expectations under any input law.
    balanced_targets = [t for t in star.TS if all(c.bit_count() == 2 for c in topology(t))]
    assert len(balanced_targets) == 3
    balanced_profile_checks = 0
    for g in range(15):
        for h in range(15):
            low, standard, high = (cache[a, g, h] for a in (F(1, 4), F(1, 2), F(3, 4)))
            for target in balanced_targets:
                assert (low.get(target, F()) + 2 * high.get(target, F())) / 3 == standard.get(target, F())
                balanced_profile_checks += 1
    # All possible comparison roots and endpoint sign certificates, exactly.
    refined=(F(0),F(1,3),F(1,2),F(2,3),F(3,4),F(1))
    comparison_checks=0;roots={F(0),F(1)}
    for g,d in enumerate(star.DS):
        for h,e in enumerate(star.DS):
            f=star.add(d,e);roots.update(star.breaks(f))
            states=[list(range(4))]+[[star.node(i,j)]+[k for k in range(4) if k not in (i,j)] for i,j in combinations(range(4),2)]
            for st in states:
                forms=[star.cd(f,A,B) for A,B in combinations(st,2)]
                for A,B in combinations(forms,2):
                    z=tuple(a-b for a,b in zip(A,B))
                    for l,u in zip(refined,refined[1:]):
                        assert star.evala(z,l)*star.evala(z,u)>=0
                        comparison_checks+=1
    assert sorted(roots)==list(refined)
    groups=((F(0),),(F(1,6),F(1,4),F(1,3),F(5,12)),(F(1,2),),
            (F(7,12),F(3,5)),(F(2,3),),(F(17,24),F(3,4),F(7,8)),(F(1),))
    class_checks=0
    for grp in groups:
        for a in grp:
            for g in range(15):
                for h in range(15):
                    assert cache[a,g,h]==cache[grp[0],g,h];class_checks+=1
    signatures=[tuple(tuple(sorted(cache[grp[0],g,h].items(),key=lambda z:repr(z[0]))) for g in range(15) for h in range(15)) for grp in groups]
    assert len(set(signatures))==7
    # All leaf relabelings and all output events, cached exact laws.
    relabel_checks=0
    for p in permutations(range(4)):
        idx=[star.TS.index(ren(t,p)) for t in star.TS]
        assert sorted(idx)==list(range(15))
        for a in star.REPRESENTATIVES:
            for g in range(15):
                for h in range(15):
                    expected={ren(t,p):z for t,z in cache[a,g,h].items()}
                    assert cache[a,idx[g],idx[h]]==expected;relabel_checks+=1
    # Table in Lean must match the independent (bitmask-verified) kernels byte for value.
    source=(Path(__file__).resolve().parents[1]/'lean/StarBias/Tables.lean').read_text()
    block=source.split('def targetNumerators',1)[1].split('/-- All entries',1)[0]
    nums=[tuple(map(int,x)) for x in re.findall(r'\((\d+),(\d+)\)',block)]
    assert len(nums)==7*15*15
    expected=[]
    for a in star.REPRESENTATIVES:
        for g in range(15):
            for h in range(15):
                law=cache[a,g,h]
                expected.append(tuple(int(36*law.get(star.TS[t],F())) for t in (0,12)))
    assert nums==expected
    X,Y=s.symbols('X Y');polys={}
    for shape,law,target in [('cat',star.caterpillar_law(X,Y),star.TS[0]),('bal',star.balanced_law(X,Y),star.TS[12])]:
        assert s.expand(sum(law.values())-1)==0
        vals=[s.expand(sum(law[t]*law[u]*cache[a,g,h].get(target,F()) for g,t in enumerate(star.TS) for h,u in enumerate(star.TS))) for a in star.REPRESENTATIVES]
        block=source.split(f'def {shape}Polynomial (X Y : ℝ) : Fin 7 → ℝ := ![',1)[1].split(']',1)[0]
        lean=[s.sympify(e.strip().replace('^','**'),locals={'X':X,'Y':Y}) for e in block.strip().split(',')]
        assert len(lean)==7 and all(s.expand(a-b)==0 for a,b in zip(vals,lean))
        polys[shape]=vals
    A=X*(1-X)*Y*(Y**3-3*Y**2+3)/81
    B=X*Y**2*(1-Y)*(6-X*(Y**3+Y**2-Y+3))/54
    C=polys['cat'];D=polys['bal']
    assert s.expand(C[1]/3+2*C[3]/3-C[2]-A)==0
    assert s.expand(C[5]-C[3]-B)==0
    assert s.expand(C[4]-(C[3]+C[5])/2)==0
    assert s.expand(D[3]-D[5])==s.expand(D[4]-D[5])==0
    assert s.expand(D[1]/3+2*D[5]/3-D[2])==0
    assert s.expand(Y**3-3*Y**2+3-(1+(1-Y)*(2+2*Y-Y**2)))==0
    assert s.expand(6-X*(Y**3+Y**2-Y+3)-(2+4*(1-X)+X*(1-Y)*(Y+1)**2))==0
    # Complete mixture cone identities and endpoint constraints (symbolic, not sampled).
    w=s.symbols('w0:7');W=w[3]+w[4]+w[5]
    constraint={w[0]:0,w[6]:0,w[1]:W/2,w[2]:1-s.Rational(3,2)*W}
    mixC=sum(wi*pi for wi,pi in zip(w,C));mixD=sum(wi*pi for wi,pi in zip(w,D))
    assert s.expand((mixC-C[2]).subs(constraint)-s.Rational(3,2)*W*A-(w[4]/2+w[5])*B)==0
    assert s.expand((mixD-D[2]).subs(constraint))==0
    assert [s.factor(z.subs({X:0,Y:0})) for z in C]==[s.Rational(1,3),1,1,1,1,1,s.Rational(1,3)]
    assert [s.factor(z.subs({X:1,Y:1})) for z in C]==list(map(s.Rational,[F(1,18),F(11,162),F(31,486),F(5,81),F(5,81),F(5,81),F(29,486)]))
    # Counterexample to the unproved heterogeneous-locus extension.
    law1=star.caterpillar_law(F(1,10),F(9,10));law2=star.caterpillar_law(F(9,10),F(1,10))
    pp=[sum(law1[t]*law2[u]*cache[a,g,h].get(star.TS[0],F()) for g,t in enumerate(star.TS) for h,u in enumerate(star.TS)) for a in star.REPRESENTATIVES]
    hetero_gain=pp[1]/3+2*pp[5]/3-pp[2]
    assert hetero_gain<0
    return {'recursive_vs_independent_bitmask_kernels':kernel_checks,
            'balanced_output_profile_checks':balanced_profile_checks,
            'affine_endpoint_sign_certificates':comparison_checks,
            'refined_class_kernel_comparisons':class_checks,
            'relabelled_kernel_comparisons':relabel_checks,
            'lean_target_numerator_entries':len(nums)*2,
            'symbolic_risk_polynomials':14,
            'heterogeneous_locus_counterexample_gain':str(hetero_gain),
            'status':'exact checks passed'}

if __name__=='__main__':
    result=verify();print(json.dumps(result,indent=2))
