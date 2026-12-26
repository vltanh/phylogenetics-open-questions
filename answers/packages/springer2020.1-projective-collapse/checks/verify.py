#!/usr/bin/env python3
"""Independent finite genealogy, exact contraction, and numerical history checks."""
import itertools,json,math,pathlib
from fractions import Fraction as F
from scipy.integrate import quad
from quartet_weights import quartet_path,weights,edge_sides
HERE=pathlib.Path(__file__).resolve().parent


def leaves(t):return {t} if isinstance(t,int) else leaves(t[0])|leaves(t[1])
def clades(t):return [leaves(t)] if isinstance(t,int) else [leaves(t)]+clades(t[0])+clades(t[1])
def topology(t):
    cs=clades(t)
    for k,p in enumerate(({0,1},{0,2},{0,3})):
        if p in cs or (set(range(4))-p) in cs:return k
    raise AssertionError(t)

def history(first,second):
    nodes=list(range(4));i,j=first
    a=nodes.pop(j);b=nodes.pop(i);nodes.append((b,a))
    u,v=second;c=nodes.pop(v);d=nodes.pop(u);nodes.append((d,c))
    return (nodes[0],nodes[1])

hist=[]
for p in itertools.combinations(range(4),2):
    for j in itertools.combinations(range(3),2):hist.append((p,j,topology(history(p,j))))
assert [sum(q==k for _,_,q in hist) for k in range(3)]==[6,6,6]
for p,j,k in hist:
    assert k==next(q for q,a in enumerate(({0,1},{0,2},{0,3})) if set(p)==a or set(p)==set(range(4))-a)

# Exact enumeration of independently retained full-tree edges. Contracted topology
# is recovered from the resulting graph, independently of the product formula.
def contract(tree,kept):
    parent={u:u for e in tree['edges'] for u in e[:2]}
    def find(x):
        while parent[x]!=x:x=parent[x]
        return x
    sides=edge_sides(tree)
    for idx,(u,v,l) in enumerate(tree['edges']):
        a,b,_=sides[idx]
        if min(len(a),len(b))>=2 and idx not in kept:parent[find(v)]=find(u)
    es=[]
    for u,v,l in tree['edges']:
        a,b=find(u),find(v)
        if a!=b:es.append((a,b,l))
    return {'edges':es,'taxa':tree['taxa']}

example={'taxa':['a','b','c','d','e','f'], 'edges':[
 ['a','u',1],['b','u',1],['u','v',1],['c','v',1],['v','w',2],
 ['d','w',1],['w','x',1],['e','x',1],['f','x',1]]}
internal=[i for i,(a,b,l) in enumerate(edge_sides(example)) if min(len(a),len(b))>=2]
qs=list(itertools.combinations(example['taxa'],4)); observed={q:F(0) for q in qs}
for mask in range(1<<len(internal)):
    kept=set();prob=F(1)
    for j,i in enumerate(internal):
        fail=F(2,3)**example['edges'][i][2]
        if mask>>j&1:kept.add(i);prob*=1-fail
        else:prob*=fail
    collapsed=contract(example,kept)
    for q in qs:
        if quartet_path(collapsed,q)[0] is not None:observed[q]+=prob
for q in qs:
    _,ls=quartet_path(example,q)
    assert observed[q]==1-F(2,3)**sum(ls)

# Independently integrate explicit root-stage waiting densities and compare the
# derived hyperexponential tail and Laplace transform.
maxerr=0.0
for threshold in [0.0,.2,1.,3.]:
    for shift in [0.,.3,2.]:
        a=max(threshold-shift,0)
        integrated=F(2,3)*math.exp(-3*a)+float(F(1,3))*quad(
            lambda y:3*math.exp(-3*y)*math.exp(-max(a-y,0)/2),0,math.inf,points=None,epsabs=2e-11)[0]
        closed=.6*math.exp(-3*a)+.4*math.exp(-a/2)
        maxerr=max(maxerr,abs(integrated-closed));assert abs(integrated-closed)<3e-9
for lam in [.1,.5,1.,2.,4.]:
    direct=quad(lambda y:3*math.exp(-(3+lam)*y)*(2/3+1/(3*(1+2*lam))),0,math.inf)[0]
    lap=(3+4*lam)/((3+lam)*(1+2*lam))
    assert abs(direct-lap)<1e-10

# Full rooted-shape histories for threshold retention, including the three-lineage
# caterpillar epoch. Integral formulas are separately coded from Lean definitions.
def survW(x):return 1. if x<=0 else .6*math.exp(-3*x)+.4*math.exp(-x/2)
def after(t,r,cut):
    lo=max(cut-r,0)
    before=0 if lo>=t else math.exp(-lo)-math.exp(-t)
    return before+math.exp(-t)*survW(cut-r-t)
def integrate(f,t):return quad(f,0,t,epsabs=2e-9,limit=100)[0] if t else 0.
rows=[]
for s,t,cut in [(.1,.2,0.),(.1,.7,.5),(.7,.2,2.),(1.,2.,4.),(2.,.1,1.)]:
    catB=math.exp(-s)/3*(math.exp(-3*t)*survW(cut)+integrate(lambda x:3*math.exp(-3*x)*after(t-x,0,cut),t))
    catA=integrate(lambda u:math.exp(-u)*after(t,s-u,cut),s)
    balB=math.exp(-s-t)/3*survW(cut)
    balA=math.exp(-t)*integrate(lambda u:math.exp(-u)*survW(cut-s+u),s)+math.exp(-s)*integrate(lambda v:math.exp(-v)*survW(cut-t+v),t)
    balA+=integrate(lambda u:math.exp(-u)*integrate(lambda v:math.exp(-v-max(cut-(s+t-u-v),0)/2),t),s)
    assert catA>0 and balA>0
    assert 0<=3*catB+catA<=1+1e-8 and 0<=3*balB+balA<=1+1e-8
    if cut==0:
        assert abs(catB-math.exp(-s)/3)<1e-10
        assert abs(balB-math.exp(-s-t)/3)<1e-10
        assert abs(catA-(1-math.exp(-s)))<1e-10
        assert abs(balA-(1-math.exp(-s-t)))<1e-10
    rows.append(dict(s=s,t=t,threshold=cut,caterpillar_background=catB,caterpillar_excess=catA,balanced_background=balB,balanced_excess=balA))
assert list(weights(example,'threshold',.5))
assert list(weights(example,'poisson',1.))
# A fixed threshold is not stable under path subdivision, even with no stochastic model.
assert (F(3,4)<1 and F(3,4)<1) and not (F(3,4)+F(3,4)<1)
result={'finite_ranked_histories':len(hist),'full_tree_contraction_masks':1<<len(internal),'quartet_paths':len(qs),'root_tail_integral_cases':12,'root_laplace_cases':5,'threshold_history_cases':rows,'max_root_tail_error':maxerr,'status':'passed; numerical integrals are diagnostics, not proof certificates'}
(HERE/'results.json').write_text(json.dumps(result,indent=2)+'\n')
(HERE/'example.json').write_text(json.dumps(example,indent=2)+'\n')
print(json.dumps(result,indent=2))
