#!/usr/bin/env python3
"""Independent finite-state checks, exact arithmetic, and interval boundary checks."""
from fractions import Fraction as Q
from itertools import product
import json
from pathlib import Path
import random
from calibrate import jc_scores, scores_from_law, calibrate, mix_scores


def full_law(xs):
    """Direct internal-state sum; does not use any closed-form score formula."""
    a,b,c,d,t = xs
    def K(x,i,j): return ((1+3*x) if i==j else (1-x))/4
    mats = {x:[[K(x,i,j) for j in range(4)] for i in range(4)] for x in xs}
    law = {}
    for x in product(range(4),repeat=4):
        law[x] = sum((mats[t][u][v]*mats[a][u][x[0]]*mats[b][u][x[1]]*
                      mats[c][v][x[2]]*mats[d][v][x[3]]
                      for u in range(4) for v in range(4)),Q(0))/4
    return law


def run():
    rng = random.Random(2014)
    params = list(product((Q(1,5),Q(4,5)),repeat=5))
    params += [tuple(Q(rng.randrange(1,20),20) for _ in range(5)) for _ in range(16)]
    feasible = infeasible = 0
    for xs in params:
        law = full_law(xs)
        assert sum(law.values()) == 1 and min(law.values()) > 0
        raw = scores_from_law(law)
        formula = jc_scores(*xs)
        assert raw.quartets == formula.quartets
        # The three pairing conventions can order residual candidates differently.
        assert all(sorted(a)==sorted(b) for a,b in zip(raw.residuals,formula.residuals))
        assert raw.mean == formula.mean > 0
        a,b,c,d,t=xs
        P=a*b*c*d
        A=a*b+c*d+2*P; B=a*c+b*d+2*P; C=a*d+b*c+2*P
        p,q,r=formula.quartets
        assert p-q==Q(3,16)*(A-t*B)
        assert p-r==Q(3,16)*(A-t*C)
        assert (max(q,r)<p)==(t*max(B,C)<A)
        report=calibrate(formula)
        F,m=max(q,r),formula.mean
        if F<p:
            feasible+=1
            lo,hi=100*F/m,100*p/m
            def works(c):return q<c*m/100 and r<c*m/100<=p
            assert not works(lo) and works(hi) and works((lo+hi)/2)
            assert not works(hi+Q(1,1000))
            rho=m*(p-F)/(2*m+p+F)
            s=(p+F)/(2*m)
            for delta in (Q(0),rho/2,rho*Q(999,1000)):
                for T1,F1,m1 in product((p-delta,p+delta),(F-delta,F+delta),(m-delta,m+delta)):
                    assert F1<s*m1<=T1
            assert F+rho == s*(m-rho)
        else:
            infeasible+=1
            for c0 in range(0,201,5):
                assert not (q<c0*m/100 and r<c0*m/100<=p)
        assert report['feasible']==(F<p)
    # Mixture: compare pooled probabilities to pooled residual-event formulas.
    xs,ys=params[4],params[-3]
    L,M=full_law(xs),full_law(ys)
    lam=Q(2,5)
    mixed={x:lam*L[x]+(1-lam)*M[x] for x in L}
    direct=scores_from_law(mixed)
    combined=mix_scores([{'weight':str(lam),'fidelities':list(map(str,xs))},
                         {'weight':str(1-lam),'fidelities':list(map(str,ys))}])
    assert direct.quartets==combined.quartets and direct.mean==combined.mean
    # Explicit examples used in the manuscript.
    impossible=jc_scores(Q(1,10),Q(9,10),Q(1,10),Q(9,10),Q(9,10))
    balanced=jc_scores(Q(1,10),Q(1,10),Q(1,10),Q(1,10),Q(1,2))
    assert not calibrate(impossible)['feasible']
    assert min(balanced.quartets)>balanced.mean/10
    report={'status':'passed','full_JC_site_laws':len(params),
            'full_site_patterns_per_law':256,'feasible':feasible,'infeasible':infeasible,
            'mixture_checks':1,'examples':{
                'no_cutoff':calibrate(impossible),'balanced_c10':calibrate(balanced)},
            'Lean_compiled':False,'method':'Independent exact finite-state sums and error-box corners'}
    out=Path(__file__).with_name('verification.json')
    out.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({k:v for k,v in report.items() if k!='examples'},indent=2))


if __name__=='__main__': run()
