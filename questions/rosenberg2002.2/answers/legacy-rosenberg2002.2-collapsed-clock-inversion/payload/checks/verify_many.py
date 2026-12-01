#!/usr/bin/env python3
"""Exact independent checks for the arbitrary-outgroup family and root filter."""
from fractions import Fraction as Q
from itertools import product
import json
from pathlib import Path
from infer_many import (coefficients, law, invert, model_polynomials, evaluate,
                        isolate, sturm, root_count, mul, power, sub, sign)
from many_oracle import oracle
from verify import oracle as labelled_oracle


def main():
    laws = labelled = inverses = irrational = invalid = 0
    grid = [Q(1,7), Q(1,2), Q(6,7), Q(1)]
    for q in range(1,21):
        for x,y in product(grid,repeat=2):
            expected = law(q,x,y)
            assert expected == oracle(x,y,(2,1,q))
            assert sum(expected)==1 and min(expected)>0
            laws += 1
            a,b=coefficients(q);z=x*y;d=expected[1]-expected[2]
            f,h,n,p,upper,lower=model_polynomials(q,d,expected[2])
            assert evaluate(p,z)==0 and evaluate(n,z)>0
            assert evaluate(upper,z)>=0 and evaluate(lower,z)>=0
            assert len(p)-1 == (3 if q==1 else 7 if q==2 else 11)
        for x,y in [(Q(1,2),Q(1,2)),(Q(1),Q(1,3)),(Q(1,4),Q(1)),(Q(1),Q(1))]:
            ab,ac,bc=law(q,x,y)
            result=invert(q,ac,bc,bits=36)
            assert result['status']=='identified'
            xl,xr=map(Q,result['x_interval']);yl,yr=map(Q,result['y_interval'])
            assert xl<=x<=xr and yl<=y<=yr
            assert max(xr-xl,yr-yl)<=Q(1,2**36)
            assert result['certificate_signs_N_H_K']==[1,sign(1-y),sign(1-x)]
            inverses += 1
    for q in range(1,5):
        for x,y in [(Q(2,5),Q(3,5)),(Q(1),Q(1,2))]:
            assert law(q,x,y)==labelled_oracle(x,y,(2,1,q))
            labelled+=1
    for q in [1,2,3,20,1000,1000000]:
        for ac,bc in [(Q(3,10),Q(1,5)),(Q(21,100),Q(19,100))]:
            result=invert(q,ac,bc,bits=40)
            assert result['status']=='identified'
            zl,zr=map(Q,result['z_interval'])
            p=tuple(map(Q,result['polynomial_coefficients_ascending']))
            assert zl==zr and evaluate(p,zl)==0 or root_count(sturm(p),zl,zr)==1
            assert result['certificate_signs_N_H_K']==[1,1,1]
            irrational+=1
        for ac,bc in [(Q(1,3),Q(1,3)),(Q(1,5),Q(3,10)),(Q(11,100),Q(6,100))]:
            assert invert(q,ac,bc)['status']=='outside_model_image'
            invalid+=1
    # Repeated roots, a right-endpoint root, and exact sign-zero detection.
    z=(Q(),Q(1))
    test=mul(mul(power(sub(z,(Q(1,4),)),2),sub(z,(Q(1,2),))),
             mul(power(sub(z,(Q(1),)),3),sub(z,(Q(-1),))))
    roots=isolate(test)
    assert len(roots)==3
    for root,point in zip(roots,[Q(1,4),Q(1,2),Q(1)]):
        assert root.sign_at(sub(z,(point,)))==0
    # Non-rational algebraic roots and gcd-based zero decisions.
    test=mul(sub(power(z,2),(Q(1,2),)),sub(power(z,2),(Q(1,3),)))
    roots=isolate(test)
    assert len(roots)==2
    assert roots[0].sign_at(sub(power(z,2),(Q(1,3),)))==0
    assert roots[1].sign_at(sub(power(z,2),(Q(1,2),)))==0
    assert roots[0].sign_at(sub(power(z,2),(Q(1,2),)))==-1
    results={'count_state_full_laws':laws,'labelled_cross_checks':labelled,
             'rational_and_boundary_inversions':inverses,'algebraic_root_inversions':irrational,
             'infeasible_inputs_rejected':invalid,'root_isolation_regressions':2,
             'largest_outgroup_in_inverse':1000000,'oracle_outgroup_range':[1,20],
             'arithmetic':'Python Fraction; exact Sturm and polynomial gcd; no simulation',
             'Lean_invoked':False}
    print(json.dumps(results,indent=2))
    Path(__file__).with_name('many_results.json').write_text(json.dumps(results,indent=2)+'\n')


if __name__=='__main__':
    main()
