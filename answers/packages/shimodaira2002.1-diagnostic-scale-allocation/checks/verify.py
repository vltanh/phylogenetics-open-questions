#!/usr/bin/env python3
"""Independent exact checks; these do not run or certify Lean."""
import itertools
import json
import random
from fractions import Fraction as F
from pathlib import Path
import sympy as sp
import allocate as a

HERE=Path(__file__).resolve().parent
rng=random.Random(200201)
counts={}


def independent_value(base,matrices,weights):
    A,B,D=map(F,base)
    for (aa,bb,dd),w in zip(matrices,weights):
        A+=F(aa)*F(w); B+=F(bb)*F(w); D+=F(dd)*F(w)
    assert A>0 and A*D>B*B
    return (A+D+2*B)/(A*D-B*B)


def allocations(costs,budget):
    if not costs:
        yield ()
        return
    for n in range(budget//costs[0]+1):
        for tail in allocations(costs[1:],budget-n*costs[0]):
            yield (n,)+tail


u,v,s,t,A,B,D,C,z=sp.symbols('u v s t A B D C z',real=True)
P=(A+C*s*s,B+C*s*t,D+C*t*t)
E=(u*u-s*s,u*v-s*t,v*v-t*t)
assert sp.expand(a.determinant(E)+(u*t-v*s)**2)==0
assert sp.expand(a.determinant(a.add(P,a.scale(z,E)))-
    (a.determinant(P)+(E[0]*P[2]+P[0]*E[2]-2*P[1]*E[1])*z+a.determinant(E)*z*z))==0
n0,n1,q0,q1,q2=sp.symbols('n0 n1 q0 q1 q2')
N=n0+n1*z; Q=q0+q1*z+q2*z*z
assert sp.expand(sp.diff(N,z)*Q-N*sp.diff(Q,z)-
    (n1*q0-n0*q1-2*n0*q2*z-n1*q2*z*z))==0
counts['symbolic_pair_identities']=3

exact_candidates=0
rounded_checked=0
for case in range(32):
    m=2+case%3
    base=(F(3),F(1),F(2))
    vectors=[(rng.randint(-3,4),rng.randint(1,4)) for _ in range(m)]
    per=[(u*u,u*v,v*v) for u,v in vectors]
    costs=[rng.randint(1,3) for _ in range(m)]
    H=[tuple(F(x,c) for x in hi) for hi,c in zip(per,costs)]
    budget=8+case%5
    w,cert=a.solve_exact(base,H,budget)
    assert cert['optimal'] and a.sign(cert['gap'])==0
    assert sum(a.sign(wi)>0 for wi in w)<=2
    rounded=a.round_pair(base,H,costs,w,budget)
    assert sum(n*c for n,c in zip(rounded['extra_counts'],costs))<=budget
    best_integer=None
    for ns in allocations(costs,budget):
        V=independent_value(base,per,ns)
        assert a.sign(sp.Rational(V.numerator,V.denominator)-cert['value'])>=0
        best_integer=V if best_integer is None else min(best_integer,V)
        exact_candidates+=1
    Vr=independent_value(base,per,rounded['extra_counts'])
    assert Vr>=best_integer
    assert a.sign(sp.Rational(Vr.numerator,Vr.denominator)-rounded['value'])==0
    if rounded['uniform_factor'] is not None:
        assert a.sign(rounded['actual_ratio_to_continuous_optimum']-rounded['uniform_factor'])<=0
    rounded_checked+=1
counts['exact_design_instances']=32
counts['independent_integer_allocations']=exact_candidates
counts['rounding_instances']=rounded_checked

# Many active scales on the same KKT line, with an SPD residual baseline.
for m in range(3,18):
    vectors=[(F(i+2),F(i+1)) if i%2 else (F(i+1),F(i+2)) for i in range(m)]
    H=[(u*u,u*v,v*v) for u,v in vectors]
    w=[F(1,100*m**4)]*m
    C=sum(w)
    total=[sum(wi*hi[k] for wi,hi in zip(w,H)) for k in range(3)]
    base=(1-total[0],-total[1],1-total[2])
    assert base[0]*base[2]>base[1]**2
    cert=a.certificate(tuple(map(sp.Rational,base)),H,list(map(sp.Rational,w)),sp.Rational(C))
    assert cert['optimal'] and a.sign(cert['gap'])==0
    # Reconstruct the concrete affine-line compression independently in fractions.
    aa=[u*(u-v) for u,v in vectors]
    bb=[v*(u-v) for u,v in vectors]
    lo=min(range(m),key=aa.__getitem__); hi=max(range(m),key=aa.__getitem__)
    T=sum(wi*ai for wi,ai in zip(w,aa))
    alpha=(C*aa[hi]-T)/(aa[hi]-aa[lo])
    beta=C-alpha
    assert alpha>=0 and beta>=0
    assert alpha*aa[lo]+beta*aa[hi]==T
    assert alpha*bb[lo]+beta*bb[hi]==sum(wi*bi for wi,bi in zip(w,bb))
    assert independent_value(base,[H[lo],H[hi]],[alpha,beta])==2
counts['many_support_compressions']=15

edges=[([(1,1,1)],0), ([(1,1,1)],1),
       ([(1,1,1),(4,4,4)],12),
       ([(1,1,1),(1,1,1)],12),
       ([(1,0,0),(0,0,1)],8)]
for H,C in edges:
    w,cert=a.solve_exact((2,0,2),H,C)
    assert cert['optimal']
counts['degenerate_boundary_instances']=len(edges)

for filename in ['example.json','au-example.json']:
    data=json.loads((HERE/filename).read_text())
    result=a.run(data)
    assert result['certificate']['optimal']
    assert all(n>=b for n,b in zip(result['total_counts'],data['protected']))
    (HERE/(filename.removesuffix('.json')+'-result.json')).write_text(
        json.dumps(a.encode(result),indent=2)+'\n')
counts['end_to_end_inputs']=2

invalid=[((0,0,0),[(1,1,1)],10),((1,0,1),[],10),
         ((1,0,1),[(1,0,1)],10),((1,0,1),[(1,1,1)],-1)]
for base,H,C in invalid:
    try:
        a.solve_exact(base,H,C)
    except ValueError:
        pass
    else:
        raise AssertionError('Invalid input accepted')
counts['invalid_inputs_rejected']=len(invalid)
for change in [{'protected':[1.5,10,10]},{'costs':[1,0,1]}]:
    data=json.loads((HERE/'example.json').read_text())
    data.update(change)
    try:
        a.run(data)
    except ValueError:
        pass
    else:
        raise AssertionError('Invalid protected count or cost accepted')
    counts['invalid_inputs_rejected']+=1

(HERE/'verification.json').write_text(json.dumps(counts,indent=2)+'\n')
print(json.dumps(counts,indent=2))
