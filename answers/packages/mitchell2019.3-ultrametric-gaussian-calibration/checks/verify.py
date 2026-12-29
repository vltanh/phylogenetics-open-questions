#!/usr/bin/env python3
"""Independent exact and numerical regressions; not substitutes for proofs."""
from fractions import Fraction as F
from itertools import product, permutations
import json
import math
from pathlib import Path
import calibrate as c


def inv3(s):
    d=c.det3(s)
    # Cofactor transpose, written independently of the score calculation.
    return [[((-1)**(i+j))*(s[[k for k in range(3) if k!=j][0]][[k for k in range(3) if k!=i][0]]*
              s[[k for k in range(3) if k!=j][1]][[k for k in range(3) if k!=i][1]]-
              s[[k for k in range(3) if k!=j][0]][[k for k in range(3) if k!=i][1]]*
              s[[k for k in range(3) if k!=j][1]][[k for k in range(3) if k!=i][0]])/d
             for j in range(3)] for i in range(3)]


def quad(w,x,y):
    return sum((x[i]*w[i][j]*y[j] for i in range(3) for j in range(3)),F(0))


def profile(d,s):
    w=inv3(s); one=[F(1)]*3
    xx=quad(w,d,d); hh=quad(w,one,one); hx=quad(w,one,d)
    result=[]
    for k in range(3):
        v=[F(-int(i==k)) for i in range(3)]
        hv=quad(w,one,v); vv=quad(w,v,v); vx=quad(w,v,d)
        t=max(F(0),(vx-hv*hx/hh)/(vv-hv*hv/hh))
        height=(hx-hv*t)/hh
        residual=[d[i]-height-t*v[i] for i in range(3)]
        result.append(quad(w,residual,residual))
    return min(result)


def exact_checks():
    covariances=[]
    for u,v,w in product([-1,0,1],repeat=3):
        b=[[F(1),F(0),F(0)],[F(u),F(1),F(0)],[F(v),F(w),F(1)]]
        s=[[sum(b[i][k]*b[j][k] for k in range(3)) for j in range(3)] for i in range(3)]
        covariances.append(s)
    counts={"exact_profile_comparisons":0,"permutation_checks":0,"translation_checks":0,
            "tail_event_partitions":0,"normal_enclosures":0,"clamp_checks":0}
    for s in covariances:
        for tup in product(range(-2,3),repeat=3):
            d=list(map(F,tup)); stat=c.score_squared(d,s)
            assert stat==profile(d,s)
            counts["exact_profile_comparisons"]+=1
            assert c.score_squared([x+F(7,3) for x in d],s)==stat
            counts["translation_checks"]+=1
        for p in permutations(range(3)):
            d=[F(2),F(-1,3),F(4)]
            assert c.score_squared([d[i] for i in p],[[s[i][j] for j in p] for i in p])==c.score_squared(d,s)
            counts["permutation_checks"]+=1
    for x,y,z in product(map(F,range(-2,3)),repeat=3):
        for a,b,cc in [(F(1),F(1),F(1)),(F(1),F(2),F(3)),(F(3),F(2),F(1))]:
            score=max(F(0),min((x-y)/a,(x-z)/b),min((y-x)/a,(y-z)/cc),min((z-x)/b,(z-y)/cc))
            for r in [F(0),F(1,3),F(1),F(2)]:
                events=[r*a<x-y and r*b<x-z,r*a<y-x and r*cc<y-z,r*b<z-x and r*cc<z-y]
                assert sum(events)==int(score>r)
                counts["tail_event_partitions"]+=1
    for s in map(F,range(-5,6)):
        for t in [F(i,3) for i in range(16)]:
            assert (max(0,s)-s)**2 <= (t-s)**2
            counts["clamp_checks"]+=1
    import mpmath as mp
    mp.mp.dps=100
    for x in [F(i,3) for i in range(-18,19)]+[F(8),F(-8)]:
        low,high=c.normal_cdf_bounds(x)
        target=(1+mp.erf(mp.mpf(x.numerator)/x.denominator/mp.sqrt(2)))/2
        conv=lambda v:mp.mpf(v.numerator)/v.denominator
        assert conv(low)<=target<=conv(high),(x,low,high,target)
        counts["normal_enclosures"]+=1
    return counts


def numerical_checks():
    import numpy as np
    from scipy.integrate import quad as integrate
    from scipy.special import ndtr
    counts={"bivariate_enclosures":0,"uniform_tail_regressions":0}
    normpdf=lambda x:math.exp(-x*x/2)/math.sqrt(2*math.pi)
    def bvn(a,b,rho):
        return integrate(lambda x:normpdf(x)*ndtr((rho*x-b)/math.sqrt(1-rho*rho)),a,12,
                         epsabs=1e-11)[0]
    for a,b,rho in product([-2.,0.,1.,3.],[-1.,0.5,2.],[-0.9,-0.25,0.,0.5,0.9]):
        lo,hi=c.bvn_tail_bounds(a,b,rho,cells=1024)
        val=bvn(a,b,rho)
        assert lo-1e-12 <= val <= hi+1e-12
        assert hi-lo<=1/1024+1e-12
        counts["bivariate_enclosures"]+=1
    covs=[np.eye(3),np.array([[2.,.2,.5],[.2,1.,-.2],[.5,-.2,1.5]]),
          np.array([[1.,.9,0.],[.9,1.,.05],[0.,.05,4.]])]
    for cov in covs:
        for short,t,r in product(range(3),[0.,.25,1.,3.,8.],[.5,1.,1.96,3.]):
            mu=np.zeros(3);mu[short]=-t
            val=0.
            for j in range(3):
                k,l=[i for i in range(3) if i!=j]
                va=cov[j,j]+cov[k,k]-2*cov[j,k]
                vb=cov[j,j]+cov[l,l]-2*cov[j,l]
                vc=cov[k,k]+cov[l,l]-2*cov[k,l]
                aa,bb=np.sqrt(va),np.sqrt(vb)
                val+=bvn(r-(mu[j]-mu[k])/aa,r-(mu[j]-mu[l])/bb,(va+vb-vc)/(2*aa*bb))
            assert val<=2*ndtr(-r)+2e-10,(cov,mu,r,val)
            counts["uniform_tail_regressions"]+=1
    return counts


def site_checks():
    from collections import Counter
    assert c.matching_counts(["AACGT","AACCT","ATGAT"]) == [2,0,0]
    for m in range(9):
        # Literal words, with the forced draws appended at the end.
        strata = []
        for j in range(m+1):
            law = Counter()
            for word in product(range(3),repeat=m-j):
                a,b,_ = sorted([word.count(0),word.count(1),word.count(2)+j])
                t = F((b-a)**2,a+b) if a+b and (a+b)**2>=m else F(0)
                law[t] += F(1,3**(m-j))
            strata.append(law)
        scores = sorted(set().union(*strata))
        p = {}
        for t in scores:
            tails = [sum(w for z,w in law.items() if z>=t) for law in strata]
            assert list(c.site_tails(m,t)) == tails
            p[t] = max(tails)
        for law in strata:
            for alpha in set(p.values()):
                assert sum(w for z,w in law.items() if p[z]<=alpha) <= alpha
    for counts in ([0,0,0],[1,2,3],[3,19,25],[8,8,9]):
        assert len({c.site_test(x) for x in permutations(counts)}) == 1
    return "exact forced-word tails, inclusive size and symmetry passed"


if __name__=="__main__":
    summary={"exact":exact_checks(),"supplementary_numerical":numerical_checks(),
             "site_test":site_checks()}
    print(json.dumps(summary,indent=2))
    Path(__file__).with_name("verification-results.json").write_text(json.dumps(summary,indent=2)+"\n")
