#!/usr/bin/env python3
"""Exact curvature certificates for arbitrary finite rational true rate laws.

The analytic reduction is supplied in Lean. SymPy's existing real-root isolation
and rational Sturm arithmetic are external primitives, not Lean-verified here.
"""
import argparse
from fractions import Fraction as F
from functools import reduce
from math import gcd, lcm, log
import json
from pathlib import Path
import sympy as sp
from classify import approximate

X=sp.Symbol("x")

def rat(q):
    q=F(q)
    return sp.Rational(q.numerator,q.denominator)

def text(q):
    return str(q)

def sparse(poly):
    return [[int(degree[0]),text(coefficient)] for degree,coefficient in poly.terms()]

def variations(sequence,x):
    signs=[sp.sign(poly.eval(x)) for poly in sequence]
    signs=[v for v in signs if v]
    return sum(a!=b for a,b in zip(signs,signs[1:]))

def canonical_law(rates,weights):
    if len(rates)!=len(weights) or not rates:
        raise ValueError("Provide equally sized nonempty rate and weight lists.")
    if any(r<0 for r in rates) or any(w<0 for w in weights):
        raise ValueError("Rates and weights must be nonnegative.")
    if sum(weights)!=1:
        raise ValueError("Weights must sum exactly to one.")
    merged={}
    for r,w in zip(rates,weights):
        if w:
            merged[r]=merged.get(r,F(0))+w
    items=sorted(merged.items())
    rates,weights=map(list,zip(*items))
    a=rates[0]
    differences=[r-a for r in rates]
    denominator=reduce(lcm,(d.denominator for d in differences),1)
    units=[int(d*denominator) for d in differences]
    common=reduce(gcd,units,0)
    delta=F(common,denominator) if common else F(1)
    indices=[int((r-a)/delta) for r in rates]
    assert all(r==a+delta*k for r,k in zip(rates,indices))
    return rates,weights,a,delta,indices

def classify_finite(rates,weights,beta,precision=8):
    rates=[F(r) for r in rates]
    weights=[F(w) for w in weights]
    beta=F(beta)
    if beta<=0 or precision<1:
        raise ValueError("Gamma shape and display precision must be positive.")
    rates,weights,a,delta,indices=canonical_law(rates,weights)
    moments=[
        sp.Poly(sum(rat(w*r**j)*X**k for r,w,k in zip(rates,weights,indices)),X,domain=sp.QQ)
        for j in range(3)
    ]
    B=(rat(beta)+1)*moments[1]**2-rat(beta)*moments[0]*moments[2]
    out={
        "model":"finite rational true rates; fixed continuous gamma fit",
        "rates":[text(r) for r in rates],
        "weights":[text(w) for w in weights],
        "beta":text(beta),
        "mean_rate":text(sum(r*w for r,w in zip(rates,weights))),
        "grid":{"a":text(a),"delta":text(delta),"indices":indices,
                "coordinate":"x=exp(-delta*t)"},
        "curvature_polynomial_sparse":sparse(B),
        "degree_bound":2*max(indices),
        "external_root_solver":"SymPy "+sp.__version__+"; not Lean-verified",
    }
    if B.is_zero:
        out.update(degree=None,zero_polynomial=True,positive_time_zeros="all",
                   positive_time_sign_changes=0,sign_intervals=[{"sign":0,"t_domain":"(0,infinity)"}])
        return out
    out["degree"]=int(B.degree())
    out["zero_polynomial"]=False
    # Remove roots at x=0 (infinite t) and x=1 (t=0) before open-interval isolation.
    zero_order=min(degree[0] for degree,coefficient in B.terms())
    Q=sp.Poly(B.as_expr()/X**zero_order,X,domain=sp.QQ)
    endpoint_order=0
    linear=sp.Poly(X-1,X,domain=sp.QQ)
    while Q.eval(1)==0:
        Q=Q.exquo(linear)
        endpoint_order+=1
    out["x_zero_factor_order"]=zero_order
    out["zero_at_time_zero_multiplicity"]=endpoint_order
    squarefree=Q.sqf_part()
    sequence=[sp.Poly(p,X,domain=sp.QQ) for p in sp.sturm(squarefree.as_expr(),X)]
    v0,v1=variations(sequence,sp.Rational(0)),variations(sequence,sp.Rational(1))
    intervals=sp.polys.polytools.intervals(Q,eps=sp.Rational(1,10**precision),
                                         inf=0,sup=1,strict=True)
    records=[]
    bounds=[]
    for index,((left,right),multiplicity) in enumerate(intervals,1):
        # Exact endpoints are interior because endpoint factors were removed.
        while left<=0 or right>=1:
            left,right=sp.polys.polytools.refine_root(squarefree,left,right,steps=1)
        assert 0<left<=right<1
        record={"root":f"alpha_{index}","x_isolating_interval":[text(left),text(right)],
                "multiplicity":int(multiplicity),"changes_sign":bool(multiplicity%2),
                "t_exact":f"-log(alpha_{index})/({delta})"}
        if left==right:
            assert Q.eval(left)==0
            record["rational_root"]=text(left)
        else:
            va,vb=variations(sequence,left),variations(sequence,right)
            assert va-vb==1 and Q.eval(left)!=0 and Q.eval(right)!=0
            record["sturm_variations"]=[va,vb]
        record["t_approx"]=approximate(out,f"Time of alpha_{index}",
            lambda left=left,right=right: -log(float((left+right)/2))/float(delta),
            strictly_positive=True)
        records.append(record)
        bounds.append((left,right))
    assert len(records)==v0-v1
    out["sturm_certificate"]={"variations_at_0":v0,"variations_at_1":v1,
        "distinct_roots_in_open_unit_interval":v0-v1,
        "isolation_polynomial_sparse":sparse(Q)}
    out["positive_time_zeros"]=list(reversed(records))
    out["positive_time_sign_changes"]=sum(record["changes_sign"] for record in records)
    samples=[]
    for index in range(len(bounds)+1):
        lower=sp.Rational(0) if index==0 else bounds[index-1][1]
        upper=sp.Rational(1) if index==len(bounds) else bounds[index][0]
        sample=(lower+upper)/2
        value=B.eval(sample)
        assert 0<sample<1 and value!=0
        samples.append({
            "x_domain":[ "0" if index==0 else f"alpha_{index}",
                         "1" if index==len(bounds) else f"alpha_{index+1}"],
            "rational_sample":text(sample),"polynomial_value":text(value),
            "sign":int(sp.sign(value))})
    out["sign_intervals_in_increasing_time"]=list(reversed(samples))
    # The complete list of roots and one nonzero rational sample per complementary
    # interval certify every sign. Large denominators may create a large degree.
    return out

def comma_fractions(value):
    return [F(piece.strip()) for piece in value.split(",")]

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rates",type=comma_fractions,default=[F(1),F(10),F(100)])
    parser.add_argument("--weights",type=comma_fractions,
                        default=[F(1,10**6),F(1,1000),F(998999,10**6)])
    parser.add_argument("--beta",type=F,default=F(1))
    parser.add_argument("--precision",type=int,default=8)
    parser.add_argument("--output",type=Path)
    args=parser.parse_args()
    result=classify_finite(args.rates,args.weights,args.beta,args.precision)
    rendered=json.dumps(result,indent=2,allow_nan=False)+"\n"
    if args.output:
        args.output.write_text(rendered)
    else:
        print(rendered,end="")

if __name__=="__main__":
    main()
