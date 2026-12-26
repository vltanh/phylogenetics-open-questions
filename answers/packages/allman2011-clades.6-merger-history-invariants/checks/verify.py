#!/usr/bin/env python3
"""Exact independent checks. No numerical simulation and no Lean compilation."""
from fractions import Fraction as F
from itertools import product, combinations
from functools import lru_cache
from collections import defaultdict
from pathlib import Path
import json
import sympy as s
from history_model import shapes, invariants, coeff, run, clades

@lru_cache(None)
def partition_step(state):
    blocks, seen = state
    out=[]
    for i,j in combinations(range(len(blocks)),2):
        union=blocks[i]|blocks[j]
        bs=tuple(sorted([x for q,x in enumerate(blocks) if q not in (i,j)]+[union]))
        out.append((bs, seen|frozenset([union])))
    return out

def partition_run(st,counts):
    if isinstance(st,str):return {((1<<(ord(st)-65),),frozenset()):F(1)}
    a,b,edge=st
    states=defaultdict(F)
    for (ba,sa),pa in partition_run(a,counts).items():
        for (bb,sb),pb in partition_run(b,counts).items():
            states[(tuple(sorted(ba+bb)),sa|sb)]+=pa*pb
    if not states:return {}
    r=len(next(iter(states))[0])-1 if edge=='root' else counts[edge]
    for _ in range(r):
        nxt=defaultdict(F)
        for state,p in states.items():
            choices=partition_step(state)
            if choices:
                for v in choices:nxt[v]+=p/F(len(choices))
        states=nxt
    return states

def mask(word):return sum(1<<(ord(c)-65) for c in word)

rows=[]; score_cases=0; literal_histories=0; bridge_checks=0
for name,st in shapes.items():
    dim=2 if name.startswith('quartet') else 3
    for t in product(range(4),repeat=dim):
        h=dict(zip('xyz',t))
        fs=run(st,h)
        if not fs:continue
        literal_histories+=len(fs)
        pd=partition_run(st,h)
        assert sum(pd.values())==1
        scores=[]
        for inv in map(coeff,invariants[name]):
            total=sum(sum(inv.get(c,0) for c in clades(f[0])[0]) for f in fs)
            alt=sum(p*sum(v for c,v in inv.items() if mask(c) in state[1]) for state,p in pd.items())
            assert total==0 and alt==0
            scores.append(0);score_cases+=1
        # Actual clade marginals match across distinct tree and partition implementations.
        n=4 if dim==2 else 5
        for C in range(1,1<<n):
            if C.bit_count()<2 or C==(1<<n)-1:continue
            nameC=''.join(chr(65+i) for i in range(n) if C>>i&1)
            pt=F(sum(nameC in clades(f[0])[0] for f in fs),len(fs))
            pp=sum(p for state,p in pd.items() if C in state[1])
            assert pt==pp; bridge_checks+=1
        rows.append({'shape':name,'merges':t,'ranked_histories':len(fs),'scores':scores})

@lru_cache(None)
def root_prob(a,b):
    if a==1 or b==0:return F(1)
    return (F(a*(a-1),2)*root_prob(a-1,b)+F(b*(b-1),2)*root_prob(a,b-1))/F((a+b)*(a+b-1),2)
for b in range(1,101):
    assert root_prob(2,b)==F(2,3*(b+1))
    assert root_prob(3,b)==F(1,(b+1)*(b+2))

# Check fan root mapping independently from scalar formulas: literal unrooted-order merger trees.
root_checks=0
for m in range(1,5):
    labels=tuple(chr(65+i) for i in range(m+3))
    from history_model import merges
    trees=merges(labels,len(labels)-1)
    def chance(C):return F(sum(C in clades(f[0])[0] for f in trees),len(trees))
    q2=chance('AB');q3=chance('ABC')
    assert q2==F(2,3*(m+2)) and q3==F(1,(m+1)*(m+2))
    root_checks+=len(trees)

fan_checks=0
for m in range(1,41):
    q2=root_prob(2,m+1);q3=root_prob(3,m)
    for delta,theta in product([F(-2,3),F(0),F(1,5),F(1)], [F(0),F(1,7),F(1,2),F(1)]):
        f0=delta*(theta*(1-q2)+(1-theta)*F(2,3))
        f1=delta*(theta*q2+(1-theta)*F(1,3))
        f2=delta*theta*(q2-q3)
        assert (2*m-1)*(f0-2*f1)-3*m*(m+1)*f2==0
        assert f0+f1==delta
        assert 3*(m+1)*(m+2)*f2==(2*m-1)*delta*theta
        fan_checks+=1

# Concrete pure-death coefficient/ODE/normalization checks; no generator table is assumed.
x=s.Symbol('x');kernel_checks=0
for k in range(11):
    lam=lambda i:s.Integer(i*(i+1)//2)
    row=[]
    for j in range(k+1):
        numerator=s.prod(lam(r) for r in range(j+1,k+1))
        p=s.expand(sum(numerator*x**lam(i)/s.prod(lam(r)-lam(i) for r in range(j,k+1) if r!=i) for i in range(j,k+1)))
        row.append(p)
        P=s.Poly(p,x)
        assert P.coeff_monomial(x**lam(j))!=0
        assert all(P.coeff_monomial(x**lam(i))==0 for i in range(j))
        kernel_checks+=1
    assert s.expand(sum(row))==1
    for j,p in enumerate(row):
        incoming=lam(j+1)*row[j+1] if j<k else 0
        assert s.expand(-x*s.diff(p,x) - incoming + lam(j)*p)==0
        assert p.subs(x,1)==(1 if j==k else 0)

out={'strata':len(rows),'source_invariant_strata':score_cases,'ranked_histories':literal_histories,
     'literal_clade_probability_comparisons':bridge_checks,'root_ranked_histories':root_checks,
     'root_recursions':200,'fan_cases':fan_checks,'kingman_polynomials':kernel_checks,'rows':rows}
(Path(__file__).parent/'results.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps({k:v for k,v in out.items() if k!='rows'},indent=2))
