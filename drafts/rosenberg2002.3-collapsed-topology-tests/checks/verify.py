#!/usr/bin/env python3
"""Independent labelled CTMC, exact conditional-size, and likelihood checks."""
from fractions import Fraction as F
from itertools import product
from math import comb, log
from pathlib import Path
import json
import sympy as sp
from infer import law_ab,law_bc,coord,swap,near_star,exact_pvalues,infer
from oracle import oracle

def score(q,p):return sum(float(a)*log(float(b)) for a,b in zip(q,p))

def main():
    x,y=sp.symbols('x y');w=6*y+x*y*y
    assert all(sp.expand(a-b)==0 for a,b in zip(law_ab(w-6,sp.Integer(1)),law_bc(x,y)))
    assert all(sp.expand(a-b)==0 for a,b in zip(swap(law_ab(w-6,sp.Integer(1))),law_bc(x,y)))
    grid=[F(1,10),F(1,4),F(1,2),F(3,4),F(9,10),F(19,20),F(99,100)]
    ctmc=0;zone=0
    for x,y in product(grid,repeat=2):
        for tree,expected in [('AB',law_ab(x,y)),('AC',swap(law_ab(x,y))),('BC',law_bc(x,y))]:
            assert oracle(x,y,tree)==expected
            assert all(v>0 for v in expected) and sum(expected)==1
            d=expected[0]-expected[1]
            assert (d>0 if tree=='AB' else d<0 if tree=='AC' else d==0)
            ctmc+=1
        if 6<6*y+x*y*y<7:
            assert near_star(law_bc(x,y));zone+=1
    count=0;max_gap=0
    for n in [12,24,36,48,60]:
      for a in range(1,n-1):
       for b in range(1,n-a):
        q=(F(a,n),F(b,n),F(n-a-b,n))
        if not near_star(q) or a==b:continue
        z=q if a>b else swap(q);u,v=coord(z)
        assert u>0 and v>0 and v<u**3 and u+v<2
        lo=u/2;hi=min(u,F(1))
        assert 2*lo**3-u*lo**2-v<0<=2*hi**3-u*hi**2-v
        for _ in range(80):
            m=(lo+hi)/2
            if 2*m**3-u*m*m-v<=0:lo=m
            else:hi=m
        yy=(lo+hi)/2;xx=2-u/yy
        assert 0<xx<1 and 0<yy<1
        assert max(abs(float(a-b)) for a,b in zip(law_ab(xx,yy),z))<1e-20
        pooled=((q[0]+q[1])/2,(q[0]+q[1])/2,q[2])
        gap=score(q,q)-score(q,pooled)
        assert gap>0
        for xx0,yy0 in [(F(1,2),F(1,2)),(F(320,361),F(19,20)),(F(99,100),F(99,100))]:
            assert score(q,law_bc(xx0,yy0))<=score(q,pooled)+1e-13
        count+=1;max_gap=max(max_gap,gap)
    test_sizes=0
    for m in range(51):
      for alpha in [F(1,100),F(1,20),F(1,10)]:
       pvs=[exact_pvalues(k,m-k) for k in range(m+1)]
       for test in range(3):
        for theta in ([F(1,2),F(2,3),F(3,4)] if test==0 else [F(1,2),F(1,3),F(1,4)] if test==1 else [F(1,2)]):
          size=sum((F(comb(m,k))*theta**k*(1-theta)**(m-k) for k in range(m+1) if pvs[k][test]<=alpha),F())
          assert size<=alpha
          test_sizes+=1
    p=law_bc(F(320,361),F(19,20))
    assert p==(F(13,36),F(13,36),F(5,18))
    result=infer(132,128,100)
    assert result['wrong_outgroup_ml_certificate'] and result['estimate']=='BC'
    assert result['confidence_set']==['AB','AC','BC']
    gap=360*(score((F(11,30),F(16,45),F(5,18)),(F(11,30),F(16,45),F(5,18)))-score((F(11,30),F(16,45),F(5,18)),p))
    report={'exact_labelled_CTMC_laws':ctmc,'true_open_zone_points':zone,
      'exact_empirical_region_and_inverse_checks':count,'exact_conditional_test_size_checks':test_sizes,
      'symbolic_boundary_aliases':2,'finite_360_locus_log_likelihood_gain_diagnostic':gap,
      'exact_true_law':[str(t) for t in p],
      'exact_arithmetic':'Fraction and symbolic polynomials; logarithms and threshold are numerical diagnostics',
      'Lean_invoked':False}
    (Path(__file__).parent/'results.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report,indent=2))
if __name__=='__main__':main()
