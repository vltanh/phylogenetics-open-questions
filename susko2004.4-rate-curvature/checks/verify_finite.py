#!/usr/bin/env python3
"""Check exact finite-rate certificates using recomputed rational Sturm chains.

The checker independently rebuilds the sparse moment numerator with Fraction
arithmetic. Root-count reasoning uses the classical Sturm theorem, not Lean.
"""
from fractions import Fraction as F
import json
from pathlib import Path
import sympy as sp
from classify_finite import classify_finite

X=sp.Symbol("x")

def as_poly(terms):
    return sp.Poly(sum(sp.Rational(c)*X**int(k) for k,c in terms),X,domain=sp.QQ)

def multiply(a,b):
    out={}
    for i,x in a.items():
        for j,y in b.items():
            out[i+j]=out.get(i+j,F(0))+x*y
    return out

def value(coefficients,x):
    return sum(c*x**k for k,c in coefficients.items())

def sturm(poly):
    p=poly.sqf_part()
    sequence=[p]
    if p.degree()>0:
        sequence.append(p.diff())
        while True:
            remainder=-sequence[-2].rem(sequence[-1])
            if remainder.is_zero:
                break
            sequence.append(remainder)
    return sequence

def variations(sequence,x):
    values=[p.eval(x) for p in sequence]
    signs=[1 if v>0 else -1 for v in values if v]
    return sum(a!=b for a,b in zip(signs,signs[1:]))

def root_count(poly,a,b):
    if poly.is_ground:
        return 0
    seq=sturm(poly)
    return variations(seq,a)-variations(seq,b)

def verify(certificate):
    c=certificate
    r=list(map(F,c["rates"]))
    w=list(map(F,c["weights"]))
    beta=F(c["beta"])
    a,delta=F(c["grid"]["a"]),F(c["grid"]["delta"])
    k=c["grid"]["indices"]
    assert len(r)==len(w)==len(k) and r==sorted(set(r))
    assert a==r[0] and all(isinstance(ki,int) and ki>=0 for ki in k)
    assert beta>0 and delta>0 and a>=0
    assert sum(w)==1 and all(v>0 for v in w)
    assert all(ri==a+delta*ki for ri,ki in zip(r,k))
    moments=[{ki:wi*ri**j for ri,wi,ki in zip(r,w,k)} for j in range(3)]
    first=multiply(moments[1],moments[1])
    second=multiply(moments[0],moments[2])
    expected={i:(beta+1)*first.get(i,F(0))-beta*second.get(i,F(0))
              for i in first.keys()|second.keys()}
    expected={i:v for i,v in expected.items() if v}
    actual={int(i):F(v) for i,v in c["curvature_polynomial_sparse"] if F(v)}
    assert actual==expected
    if not actual:
        assert c["zero_polynomial"] and c["positive_time_zeros"]=="all"
        return
    B=as_poly(c["curvature_polynomial_sparse"])
    assert c["degree"]==max(actual)<=c["degree_bound"]==2*max(k)
    z=min(actual)
    Q=sp.Poly(B.as_expr()/X**z,X,domain=sp.QQ)
    assert z==c["x_zero_factor_order"]
    order=0
    while Q.eval(1)==0:
        Q=Q.exquo(sp.Poly(X-1,X,domain=sp.QQ))
        order+=1
    assert order==c["zero_at_time_zero_multiplicity"]
    assert Q==as_poly(c["sturm_certificate"]["isolation_polynomial_sparse"])
    seq=sturm(Q)
    v0,v1=variations(seq,0),variations(seq,1)
    records=list(reversed(c["positive_time_zeros"]))
    assert v0==c["sturm_certificate"]["variations_at_0"]
    assert v1==c["sturm_certificate"]["variations_at_1"]
    assert len(records)==v0-v1==c["sturm_certificate"]["distinct_roots_in_open_unit_interval"]
    bounds=[]
    for index,record in enumerate(records,1):
        left,right=map(sp.Rational,record["x_isolating_interval"])
        assert 0<left<=right<1
        assert record["root"]==f"alpha_{index}"
        if bounds:
            assert bounds[-1][1]<left
        if left==right:
            assert Q.eval(left)==0
        else:
            assert Q.eval(left)!=0 and Q.eval(right)!=0
            assert root_count(Q,left,right)==1
            assert record["sturm_variations"]==[variations(seq,left),variations(seq,right)]
        # Repeated gcds with the derivative remove one copy of each root.
        G=Q
        multiplicity=0
        while not G.is_ground:
            present=G.eval(left)==0 if left==right else root_count(G,left,right)==1
            if not present:
                break
            multiplicity+=1
            G=sp.gcd(G,G.diff())
        assert record["multiplicity"]==multiplicity
        assert record["changes_sign"]==(multiplicity%2==1)
        bounds.append((left,right))
    samples=list(reversed(c["sign_intervals_in_increasing_time"]))
    assert len(samples)==len(bounds)+1
    for index,sample in enumerate(samples):
        x=F(sample["rational_sample"])
        lower=F(0) if index==0 else F(bounds[index-1][1])
        upper=F(1) if index==len(bounds) else F(bounds[index][0])
        assert lower<x<upper
        v=value(actual,x)
        assert v==F(sample["polynomial_value"]) and v!=0
        assert sample["sign"]==(1 if v>0 else -1)
    assert c["positive_time_sign_changes"]==sum(record["changes_sign"] for record in records)

def main():
    examples=[
        ("three rates",[1,10,100],[F(1,10**6),F(1,1000),F(998999,10**6)],1),
        ("single rate",[1],[1],1),
        ("zero law",[0,0],[F(1,3),F(2,3)],1),
        ("invariant atom",[0,2],[F(1,3),F(2,3)],1),
        ("repeated rates",[1,1,10],[F(1,4),F(1,4),F(1,2)],1),
        ("double root",[1,3],[F(1,2),F(1,2)],3),
        ("root at zero time",[1,2],[F(1,2),F(1,2)],9),
    ]
    for name,r,w,beta in examples:
        c=classify_finite(r,w,beta)
        verify(c)
        if name=="three rates":
            assert c["positive_time_sign_changes"]==4
            assert [s["sign"] for s in c["sign_intervals_in_increasing_time"]]==[1,-1,1,-1,1]
        if name=="double root":
            assert c["positive_time_zeros"][0]["multiplicity"]==2
            assert c["positive_time_sign_changes"]==0
    saved=Path(__file__).with_name("finite_example.json")
    if saved.exists():
        verify(json.loads(saved.read_text()))
    print("PASS: 7 exact arbitrary-finite certificates; independent Fraction numerator reconstruction;")
    print("recomputed rational Sturm chains, multiplicities, all root intervals and sign samples.")
    print("Three-rate example: four simple positive-time changes, signs + - + - +.")
    print("Sturm/root-isolation code is external to Lean; no Lean or Comparator execution.")

if __name__=="__main__":
    main()
