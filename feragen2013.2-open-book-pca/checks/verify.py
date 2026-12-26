#!/usr/bin/env python3
"""Independent metric, exact algebra, degeneracy and reference-search checks.
No Lean command is invoked. Floating checks supplement exact checks and do not
turn the optional --numeric mode into a certificate.
"""
from __future__ import annotations
import itertools
import json
from pathlib import Path
import random
import time
import numpy as np
import scipy
from scipy.optimize import minimize_scalar
import sympy as sp
import sys
sys.dont_write_bytecode = True
import book_pca as bp

HERE=Path(__file__).resolve().parent
Q=sp.Rational
s=bp.S
rng=random.Random(20261129)
report={'status':'pass','lean_compiled':False,'versions':{'sympy':sp.__version__,'numpy':np.__version__,'scipy':scipy.__version__}}
started=time.monotonic()


def raw_cost(a,j,k,b,slope,t):
    X=b+t;Z=slope*t
    page=j if Z>=0 else k
    height=abs(Z)
    return (X-a.x)**2+(height-a.y if page==a.page else height+a.y)**2


def direct_projection(a,j,k,b,slope):
    delta=a.x-b;D=1+slope*slope
    if a.page==j:return (delta+slope*a.y)/D
    if a.page==k:return (delta-slope*a.y)/D
    return max(Q(0),(delta-slope*a.y)/D) if delta>=0 else min(Q(0),(delta+slope*a.y)/D)

# The metric is evaluated by the page of the candidate point, independently of
# the objective's three-region rational formula.
metric_count=0
for trial in range(180):
    a=bp.Datum(Q(rng.randint(-8,8),rng.randint(1,4)),Q(rng.randint(0,8),rng.randint(1,4)),rng.randrange(4),Q(1))
    slope=Q(rng.randint(1,8),rng.randint(1,5));b=Q(rng.randint(-8,8),rng.randint(1,4))
    if trial%6==0:b=a.x+slope*a.y
    if trial%6==1:b=a.x-slope*a.y
    t=direct_projection(a,0,1,b,slope)
    value=raw_cost(a,0,1,b,slope,t)
    for v in [Q(rng.randint(-16,16),rng.randint(1,5)) for _ in range(7)]+[t-1,t,t+1]:
        assert raw_cost(a,0,1,b,slope,v)>=value
        metric_count+=1
    bound=float(abs(a.x-b)+slope*a.y+10)
    optimum=minimize_scalar(lambda u:float(raw_cost(a,0,1,float(b),float(slope),u)),bounds=(-bound,bound),method='bounded',options={'xatol':1e-11})
    assert abs(optimum.fun-float(value))<2e-6
report['raw_metric_inequalities']=metric_count
report['independent_projection_optimizations']=180

# Exact moment expansion on genuine valid regimes, including boundary slopes.
expansions=0
for trial in range(70):
    rows=[bp.Datum(Q(rng.randint(-5,5)),Q(rng.randint(0,4)),rng.randrange(4),Q(rng.randint(0,5),rng.randint(1,3))) for _ in range(5)]
    slope=Q(rng.randint(1,5),rng.randint(1,4));b=Q(rng.randint(-4,4),rng.randint(1,3))
    g=[]
    for a in rows:
        g.append(-1 if a.page==0 else 1 if a.page==1 else 1 if b<=a.x-slope*a.y else -1 if b>=a.x+slope*a.y else 0)
    A,B,C,_,_=bp.pieces(rows,0,1,g)
    expr=(A*b*b-2*B*b+C)/(1+s*s)
    direct=sum(a.w*raw_cost(a,0,1,b,slope,direct_projection(a,0,1,b,slope)) for a in rows)
    assert sp.cancel(expr.subs(s,slope)-direct)==0
    expansions+=1
report['exact_moment_expansions']=expansions

# Symbolic degree cancellation in the full stationary-intercept formula.
a0,a2,b0,b1,b2,c0,c1,c2=sp.symbols('a0 a2 b0 b1 b2 c0 c1 c2')
A=a0+a2*s*s;B=b0+b1*s+b2*s*s;C=c0+c1*s+c2*s*s
N=sp.expand(A*C-B*B);D=sp.expand(A*(1+s*s));H=sp.expand(sp.diff(N,s)*D-N*sp.diff(D,s))
assert sp.Poly(N,s).degree()==4 and sp.Poly(D,s).degree()==4 and sp.Poly(H,s).degree()==6
n=[sp.Poly(N,s).nth(i) for i in range(5)]
h=[n[1]*a0,2*n[2]*a0-2*n[0]*(a0+a2),3*n[3]*a0-n[1]*(a0+a2),4*n[4]*a0-4*n[0]*a2,n[3]*(a0+a2)-3*n[1]*a2,2*n[4]*(a0+a2)-2*n[2]*a2,-n[3]*a2]
assert sp.expand(H-sum(h[i]*s**i for i in range(7)))==0
alpha,beta=sp.symbols('alpha beta')
Nb=sp.expand(A*(alpha+beta*s)**2-2*B*(alpha+beta*s)+C)
Hb=sp.expand(sp.diff(Nb,s)*(1+s*s)-2*s*Nb)
assert sp.Poly(Hb,s).degree()==5
report['symbolic_degree_bounds']={'numerator':4,'stationary_interior':6,'stationary_boundary':5,'interior_guards':3}

# Exact sign, equality across differently scaled algebraic presentations,
# resultant evaluation, and unbounded refinement code paths.
r=sp.CRootOf(s*s-2,1)
r2=2*sp.CRootOf(2*s*s-1,1)
assert bp.compare(r,r2)==0 and len(bp.unique_algebraic([r,r2]))==1
assert bp.sign_at(s*s-2,r2)==0
assert bp.compare(bp.algebraic_value(s*s,r),Q(2))==0
assert bp.compare(bp.algebraic_value((s+1)/(s-1),r),bp.algebraic_value(3+2*s,r))==0
assert bp.compare(Q(1)+Q(1,2**500),Q(1))>0
report['exact_algebraic_primitives']=5

# Flat objectives, singleton feasible domains, repeated guard roots, zero
# guards, and infeasible constant branches.
def branch(N,D,guards):return {'N':N,'D':D,'conditions':guards,'kind':'interior','b':Q(0),'pair':(0,1),'regime':()}
constant=list(bp.exact_branch_candidates(branch(3*(1+s*s),1+s*s,[-(s-1)**2])))
assert any(bp.compare(c['s'],Q(1))==0 and bp.compare(c['value'],Q(3))==0 for c in constant)
assert list(bp.exact_branch_candidates(branch(3,1,[Q(0)])))
assert not list(bp.exact_branch_candidates(branch(3,1,[Q(-1)])))
vertex=list(bp.exact_branch_candidates(branch(s,1,[s-2,2-s])))
assert len(vertex)==1 and bp.compare(vertex[0]['value'],Q(2))==0
report['degenerate_branch_cases']=4

fixtures=[
 ('empty',{'pages':[0,1],'points':[]},Q(0)),
 ('zero_weights',{'pages':[0,1,2],'points':[{'x':0,'y':2,'page':0,'weight':0},{'x':4,'y':0,'page':2,'weight':0}]},Q(0)),
 ('horizontal_escape',{'pages':[0,1,2],'points':[{'x':-2,'y':2,'page':0},{'x':3,'y':2,'page':0}]},Q(0)),
 ('vertical',{'pages':[0,1,2],'points':[{'x':1,'y':1,'page':0},{'x':1,'y':3,'page':1}]},Q(0)),
 ('coincident_spine',{'pages':[0,1,2],'points':[{'x':-2,'y':0,'page':0},{'x':0,'y':0,'page':1},{'x':3,'y':0,'page':2}]},Q(0)),
 ('three_radial_atoms',{'pages':[0,1,2],'points':[{'x':0,'y':1,'page':i} for i in range(3)]},Q(1)),
 ('crossing_example',json.loads((HERE/'example.json').read_text()),Q(7)),
 ('weighted_plane',{'pages':[0,1],'points':[{'x':-2,'y':1,'page':0,'weight':'3/2'},{'x':1,'y':3,'page':1,'weight':2},{'x':3,'y':2,'page':0,'weight':'1/3'},{'x':0,'y':0,'page':1,'weight':0}]},None),
]
results=[]
for name,raw,expected in fixtures:
    rows,labels=bp.read_data(raw)
    start=time.monotonic();result=bp.solve(rows,labels,exact=True)
    if expected is None:
        W=sum(a.w for a in rows);mx=sum(a.w*a.x for a in rows)/W
        my=sum(a.w*(a.y if a.page==0 else -a.y) for a in rows)/W
        xx=sum(a.w*(a.x-mx)**2 for a in rows)
        yy=sum(a.w*((a.y if a.page==0 else -a.y)-my)**2 for a in rows)
        xy=sum(a.w*(a.x-mx)*((a.y if a.page==0 else -a.y)-my) for a in rows)
        expected=bp.real_roots(s*s-(xx+yy)*s+xx*yy-xy*xy)[0]
    assert bp.compare(result['value'],expected)==0,(name,result,expected)
    results.append({'name':name,'value':str(result['value']),'kind':result['kind'],'candidate_count':result['candidate_count'],'seconds':round(time.monotonic()-start,3)})
report['exact_fixtures']=results

# Exhaustive regime enumeration checks the practical arrangement pruning against
# the formally specified search on representative generic/degenerate samples.
original=bp.regimes
def all_regimes(rows,j,k):
    free=[i for i,a in enumerate(rows) if a.page not in (j,k)]
    for sides in itertools.product((-1,0,1),repeat=len(free)):
        g=[-1 if a.page==j else 1 if a.page==k else 0 for a in rows]
        for i,v in zip(free,sides):g[i]=v
        yield tuple(g)
comparisons=[]
for name in ['coincident_spine','three_radial_atoms','crossing_example']:
    raw=next(raw for n,raw,_ in fixtures if n==name)
    rows,labels=bp.read_data(raw)
    pruned=bp.solve(rows,labels,exact=True)
    bp.regimes=all_regimes
    full=bp.solve(rows,labels,exact=True)
    bp.regimes=original
    assert bp.compare(pruned['value'],full['value'])==0
    comparisons.append({'name':name,'pruned_cells':pruned['cell_count'],'all_regimes':full['cell_count'],'same_exact_optimum':True})
report['arrangement_vs_exhaustive']=comparisons

report['seconds']=round(time.monotonic()-started,3)
(HERE/'verification.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
