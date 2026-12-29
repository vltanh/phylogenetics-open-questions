#!/usr/bin/env python3
"""Backward equations, split polynomials, root scores and empirical certificates.

Requires SymPy. This calculation uses a backward Kolmogorov recursion and a
closed root-split probability, independently of the Lean forward transition
kernel and integer history counts.
"""
from pathlib import Path
import sympy as s,json
from functools import lru_cache
from itertools import combinations,product
x,y,z,w=s.symbols('x y z w'); U=63
@lru_cache(None)
def terminal(P,A):
    B=U^A
    if A in P or B in P:return s.Integer(1)
    if any(p&A and p&B for p in P):return s.Integer(0)
    n=len(P); a=sum(bool(p&A) for p in P); b=n-a
    return s.Rational(2*n,a*(a+1))/s.binomial(n,a)+s.Rational(2*n,b*(b+1))/s.binomial(n,b)-s.Rational(2,(n-1))/s.binomial(n,a)
@lru_cache(None)
def backward(Q,R,A):
    P=tuple(sorted(Q+R)); B=U^A
    if A in P or B in P:return s.Integer(1)
    if any(p&A and p&B for p in P):return s.Integer(0)
    k=len(Q)
    if k<=1:return terminal(P,A)
    rhs=0
    for i,j in combinations(range(k),2):
        Q2=tuple(sorted([p for q,p in enumerate(Q) if q not in (i,j)]+[Q[i]|Q[j]]))
        rhs+=backward(Q2,R,A)
    lam=k*(k-1)//2
    out=sum(c*w**m[0]/(lam-m[0]) for m,c in s.Poly(rhs,w).terms())
    return s.expand(out+(terminal(P,A)-out.subs(w,1))*w**lam)
def compute(A):
    out=0
    for bits in product((False,True),repeat=3):
        Q=[];R=[];v=s.Integer(1)
        for j,(bit,a,b,p) in enumerate(zip(bits,(1,4,16),(2,8,32),(x,y,z))):
            parts=[a|b] if bit else [a,b]
            if j<2:Q+=parts
            else:R+=parts
            v*=1-p if bit else p
        out+=v*backward(tuple(sorted(Q)),tuple(sorted(R)),A)
    return s.expand(out)
P=json.loads(Path(__file__).with_name('split_polynomials.json').read_text())
for key,val in P.items():
    A=sum(1<<(ord(c)-97) for c in key)
    assert s.expand(compute(A)-s.sympify(val))==0,key
print('Independent backward-Kolmogorov calculation matches the split polynomials.')
q={k:s.sympify(v) for k,v in P.items()}
scoreA=-q['ab']-2*q['acd']+2*q['ce'];scoreB=-q['cd']-2*q['abc']+2*q['ae'];scoreC=-q['ef']-2*q['abe']+2*q['ac']
S=w**4+w**3+w**2+3*w+3
expected=w*z*(1-w)/45*(15*(w+1)*(2*x+y)-2*x*y*S)
assert s.expand(scoreC-scoreA-expected)==0
print('Score C-A factorization confirmed.')
assert s.expand(scoreC-scoreB-expected.xreplace({x:y,y:x}))==0
print('Score C-B factorization confirmed.')

# Exercise the practical classifier on genuine exact model probabilities.
from fractions import Fraction
from infer_root import infer, SPLITS
substitution={x:s.Rational(1,2), y:s.Rational(2,3), z:s.Rational(3,4), w:s.Rational(1,2)}
example={key:str(q[key].subs(substitution)) for key in SPLITS}
assert json.loads(Path(__file__).with_name('example.json').read_text()) == example
for root,perm in enumerate(((2,0,1),(1,2,0),(0,1,2))):
    data={}
    for row in (SPLITS[:3],SPLITS[3:6],SPLITS[6:]):
        data.update({row[i]:example[row[perm[i]]] for i in range(3)})
    result=infer(data,Fraction(1,1000))
    assert result['winner']==('A=ab','B=cd','C=ef')[root]
    assert result['certified_given_error_bound'] is True
    assert infer(data,Fraction(1,2))['certified_given_error_bound'] is False
central={key:str(q[key].subs({**substitution,w:1})) for key in SPLITS}
assert infer(central)['winner'] is None
for bad in ({}, {**example,'ab':'-1/10'}, {**example,'cd':'2'}):
    try: infer(bad)
    except ValueError: pass
    else: raise AssertionError('Invalid probabilities were accepted')
try: infer(example,Fraction(-1,10))
except ValueError: pass
else: raise AssertionError('Negative error bound was accepted')
print('Exact classifier checks pass for each root, a central tie and error certificates.')

from infer_pooled import TAXA, ACROSS, LOSSES, canonical, scores, infer_trees

patterns = {canonical("".join(a)) for size in (2,3) for a in combinations(sorted(TAXA), size)}
assert patterns == set(q)
for i, (bad, across) in enumerate(zip(LOSSES, ACROSS)):
    mean = sum(q[k] for k in across) / 2 - sum(q[k] for k in bad)
    assert s.expand(mean - (scoreA, scoreB, scoreC)[i]) == 0
    assert all(s.expand(q[k] - q[SPLITS[i+6]]) == 0 for k in across)
    assert all(s.expand(q[k] - q[SPLITS[i+3]]) == 0 for k in bad if len(k)==3)
trees = []
for group in combinations(sorted(patterns),3):
    try:
        row = scores(list(group))
    except ValueError:
        continue
    assert max(row)-min(row) <= Fraction(3,2)
    assert scores(["".join(TAXA-set(k)) for k in group]) == row
    trees.append(group)
assert len(trees)==105
assert scores(["de","ac","abc"]) == (Fraction(1,2),-1,Fraction(1,2))
strong = ["ace","ce","df"]
assert infer_trees([strong],Fraction(1,20))["certified_topology"] is None
assert infer_trees([strong]*50,Fraction(1,20))["certified_topology"] == "(((c,d),(e,f)),(a,b))"
assert infer_trees([["ab","cd","ef"]],Fraction(1,20))["winner"] is None
for bad in (["ab","ac","ad"],["ab","ab","cd"],["ab","dc","abef"],["xx","ab","ce"]):
    try:
        scores(bad)
    except ValueError:
        continue
    raise AssertionError("Invalid tree accepted")
print("Verified pooled means, compatibility, sharpness, ties and the level rule.")
