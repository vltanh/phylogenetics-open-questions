#!/usr/bin/env python3
"""Rational interval certificate for a moderate, strictly positive witness.

No floating-point arithmetic enters any asserted bound. Every operation is
rounded outwards to a dyadic grid. Exponentials use alternating Taylor bounds;
logarithms use the positive atanh series and its explicit geometric tail.
The exact coalescent semigroup is a triangular exponential-polynomial solve.
"""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
import json
from pathlib import Path
from verify import (PARTS, CHARS, PATTERNS, SIGNS, ROOTINGS, charge, children,
                    root_values, prior_coefficients)

BITS=192
GRID=2**BITS

def floor_grid(x):
    return F(x.numerator*GRID//x.denominator, GRID)

def ceil_grid(x):
    return -floor_grid(-x)

class I:
    __slots__=('lo','hi')
    def __init__(self, lo, hi=None):
        if isinstance(lo,I) and hi is None:
            self.lo,self.hi=lo.lo,lo.hi
            return
        lo=F(lo); hi=lo if hi is None else F(hi)
        assert lo<=hi
        self.lo=floor_grid(lo); self.hi=ceil_grid(hi)
    def __add__(self,o):
        o=I(o); return I(self.lo+o.lo,self.hi+o.hi)
    __radd__=__add__
    def __neg__(self): return I(-self.hi,-self.lo)
    def __sub__(self,o): return self+-I(o)
    def __rsub__(self,o): return I(o)+-self
    def __mul__(self,o):
        o=I(o); vals=[a*b for a in (self.lo,self.hi) for b in (o.lo,o.hi)]
        return I(min(vals),max(vals))
    __rmul__=__mul__
    def __truediv__(self,o):
        o=I(o); assert o.lo>0 or o.hi<0
        return self*I(1/o.hi,1/o.lo)
    def __rtruediv__(self,o): return I(o)/self
    def __pow__(self,n):
        assert isinstance(n,int) and n>=0
        answer=I(1)
        for _ in range(n): answer=answer*self
        return answer
    def record(self):
        return dict(lower=str(self.lo),upper=str(self.hi),
                    decimal_midpoint=float((self.lo+self.hi)/2))

@lru_cache(None)
def exp_negative(x):
    """Enclose exp(-x), x a nonnegative exact rational."""
    x=F(x); assert x>=0
    halves=0
    while x>1:
        x/=2; halves+=1
    term=F(1); partial=F(1)
    for k in range(1,65):
        term*=(-x)/k; partial+=term
    # Degree 64 is an upper bound; degree 65 a lower bound.
    upper=partial; lower=partial+term*(-x)/65
    answer=I(lower,upper)
    for _ in range(halves): answer=answer*answer
    return answer

@lru_cache(None)
def log_unit(x):
    """Enclose log(x) for 1<=x<=2 using the positive atanh series."""
    assert 1<=x<=2
    y=(x-1)/(x+1); total=F(0); term=y
    for j in range(96):
        total+=term/(2*j+1); term*=y*y
    tail=2*term/(193*(1-y*y))
    return I(2*total,2*total+tail)

@lru_cache(None)
def log_exact(x):
    x=F(x); assert x>0
    k=0
    while x<1: x*=2; k-=1
    while x>=2: x/=2; k+=1
    return log_unit(x)+k*log_unit(F(2))

def log_interval(x):
    assert x.lo>0
    return I(log_exact(x.lo).lo,log_exact(x.hi).hi)

def true_intervals(T=F(1),eta=F(1,2),nu=F(1,500),lam=F(1),R=F(1,50)):
    """Solve the fixed balanced quartet semigroup without a matrix library."""
    all_coefficients=[]
    for g in CHARS:
        root=root_values(g,nu,lam)
        polynomials=[]
        for index,p in enumerate(PARTS):
            kids=children(p,(3,12))
            decay=lam*len(kids)+nu*sum(charge(x,g)!=0 for x in p)
            poly={decay:root[index]}
            for j in kids:
                for rate,coef in polynomials[j].items():
                    assert decay!=rate
                    contribution=lam*coef/(decay-rate)
                    poly[rate]=poly.get(rate,F(0))+contribution
                    poly[decay]=poly.get(decay,F(0))-contribution
            polynomials.append({r:c for r,c in poly.items() if c})
        tip=nu*sum(x!=0 for x in g)*(T-eta)+R*((g[0]!=0)+(g[2]!=0))
        all_coefficients.append(sum((coef*exp_negative(rate*eta+tip)
                                    for rate,coef in polynomials[-1].items()),I(0)))
    probabilities=[]
    for signs in SIGNS:
        probabilities.append(sum((int(s)*c for s,c in zip(signs,all_coefficients)),I(0))/256)
    return all_coefficients,probabilities

def beta_intervals(R=F(1,50),nu=F(1,500)):
    # Pair coalescence retention=250/251. The common logarithmic term makes
    # exact sorting reduce to the rational parts of the six distances.
    common=log_exact(F(251,250))/(2*nu)
    offsets=[]
    for i,j in combinations(range(4),2):
        mrca=F(1,2) if (i,j) in ((0,1),(2,3)) else F(1)
        offsets.append(mrca+R*((i in (0,2))+(j in (0,2)))/(2*nu))
    d=[common+v for v in sorted(offsets)]
    Ds=d[0]+d[1]+sum(d[2:],I(0))/2
    Da=d[0]+(d[1]+d[2])/2+2*sum(d[3:],I(0))/3
    Dp=d[0]+(d[1]+d[2])/2+2*sum(d[2:],I(0))/3
    return 3/Ds,3/Da,3/Dp

def prior_intervals(beta,shape):
    coefficients=prior_coefficients(beta,I(F(1,500)),shape,I(1))
    return [sum((int(s)*c for s,c in zip(signs,coefficients)),I(0))/256
            for signs in SIGNS]

def certify():
    cf,p=true_intervals()
    assert all(q.lo>0 for q in p)
    norm=sum(p,I(0)); assert norm.lo<=1<=norm.hi
    assert cf[0].lo<=1<=cf[0].hi
    bs,ba,bp=beta_intervals()
    index={p:i for i,p in enumerate(PATTERNS)}
    wrong=((0,2),(1,3))
    reports=[]
    for label,beta_a in [('age_recipe',ba),('printed',bp)]:
        qa=prior_intervals(beta_a,'a'); qs=prior_intervals(bs,'s')
        assert all(q.lo>0 for q in qa+qs)
        logs={'a':[log_interval(q) for q in qa],
              's':[log_interval(q) for q in qs]}
        scores=[]
        for shape,perm,split in ROOTINGS:
            score=sum((p[j]*logs[shape][index[tuple(pattern[i] for i in perm)]]
                       for j,pattern in enumerate(PATTERNS)),I(0))
            scores.append((score,shape,perm,split))
        witness=max((r for r in scores if r[3]==wrong),key=lambda r:r[0].lo)
        bad_upper=max(r[0].hi for r in scores if r[3]!=wrong)
        gap=witness[0].lo-bad_upper
        assert gap>F(1,250)  # >0.004, for both source conventions.
        reports.append(dict(convention=label,beta_s=bs.record(),beta_a=beta_a.record(),
            witness_shape=witness[1],witness_permutation=witness[2],
            witness_score=witness[0].record(),bad_score_upper=str(bad_upper),
            strict_gap_lower=str(gap),gap_decimal=float(gap),
            all_rooted_scores=[dict(shape=sh,permutation=perm,split=split,score=sc.record())
                               for sc,sh,perm,split in scores]))
    return dict(status='passed',arithmetic='outward dyadic rational intervals',
        precision_bits=BITS,exp_Taylor_degree=64,log_atanh_terms=96,
        parameters=dict(T='1',eta='1/2',lambda_='1',nu='1/500',R='1/50',
                        fast_tips=['a','c'],pendant_rate_factor='21'),
        true_split='ab|cd',wrong_split='ac|bd',probability_normalization=norm.record(),
        minimum_true_probability_lower=str(min(q.lo for q in p)),
        reports=reports,lean_compiled=False)

if __name__=='__main__':
    result=certify()
    Path(__file__).with_name('interval-results.json').write_text(json.dumps(result,indent=2)+'\n')
    print('Exact rational interval certificates:',[(r['convention'],r['gap_decimal']) for r in result['reports']])
