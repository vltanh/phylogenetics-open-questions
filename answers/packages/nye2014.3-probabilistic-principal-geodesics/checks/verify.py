from __future__ import annotations
from fractions import Fraction as F
from itertools import combinations
from math import isclose, exp, sqrt, pi
from random import Random
from scipy.integrate import quad
from model import (Rates,constants,w,K,derivative_K,curvature_K,expected_z,variance_z,
                   fisher_information,energy,exact_energy,logdensity,direct_loglike,reduced_loglike,
                   location_root,fit_line,baseline_loglike,fit_rank,sample_line,moment_gap_at_origin)

def close(a,b,tol=2e-9):return isclose(a,b,rel_tol=tol,abs_tol=tol)

def exact_energy_checks():
    rng=Random(1433); count=0
    for _ in range(3000):
        L,G=[F(rng.randint(1,9),rng.randint(1,7)) for _ in range(2)]
        if L<=G: L=G+1
        j,h=rng.sample(range(5),2); ray=rng.randrange(5)
        r=F(rng.randint(1,9),rng.randint(1,7));a=F(rng.randint(-7,7),rng.randint(1,5))
        z=(r if ray==j else -r if ray==h else F(0))
        resid=(F(0) if ray in (j,h) else r*r)
        assert exact_energy((L,G),j,h,ray,r,a)==L*resid+G*(z-a)**2
        count+=1
    return count

def normalization_checks():
    count=0
    for k in range(3,9):
      for L,G in [(1.2,0.4),(6,2),(15,1),(3,2.99)]:
        rates=Rates(L,G)
        for a in [-3.5,-1.3,0.,0.2,1.1,3.]:
          A,B,Z0=constants(k,rates)
          z=A+B*exp(-G*a*a)
          zquad=0.
          for ray in range(k):
            integrand=lambda r: exp(logdensity(k,rates,0,1,a,ray,r))
            value,err=quad(integrand,0,float('inf'),epsabs=5e-11)
            zquad+=value
          assert close(zquad,1.,1e-9),(k,rates,a,zquad)
          assert close(K(k,rates,a),G*a*a+log_normalizer_exp(A,B,G,a))
          assert close(w(k,rates,a),A*exp(G*a*a)/(A*exp(G*a*a)+B))
          count+=1
    return count

def log_normalizer_exp(A,B,G,a):return __import__('math').log(A+B*exp(-G*a*a))

def exact_ll_and_derivatives():
    rng=Random(1779); n=0
    for _ in range(350):
      k=rng.randint(3,9); rates=Rates(rng.uniform(2,5),rng.uniform(.1,1.5));
      j,h=rng.sample(range(k),2)
      sample=[(rng.randrange(k),rng.uniform(.01,9)) for _ in range(rng.randrange(1,36))]
      a=rng.uniform(-4,4)
      assert close(direct_loglike(sample,k,rates,j,h,a),reduced_loglike(sample,k,rates,j,h,a),1e-9)
      e=1e-5
      grad=(K(k,rates,a+e)-K(k,rates,a-e))/(2*e)
      sec=(derivative_K(k,rates,a+e)-derivative_K(k,rates,a-e))/(2*e)
      assert close(grad,derivative_K(k,rates,a),1e-6)
      assert close(sec,curvature_K(k,rates,a),1e-6)
      assert curvature_K(k,rates,a)>0
      assert close(curvature_K(k,rates,a),fisher_information(k,rates,a))
      aroot=location_root(k,rates,expected_z(k,rates,a))
      assert close(aroot,a,1e-9)
      n+=1
    return n

def brute_global_checks():
    from scipy.optimize import minimize_scalar
    rng=Random(7330);count=0
    for _ in range(150):
      k=rng.randrange(3,8); L=rng.uniform(1.6,5);G=rng.uniform(.2,min(1.5,L-.05))
      rates=Rates(L,G)
      data=[(rng.randrange(k),rng.uniform(.03,4)) for _ in range(rng.randint(6,22))]
      fitted=fit_line(data,k,rates)
      best=float('-inf')
      for j,h in combinations(range(k),2):
        f=lambda a: -direct_loglike(data,k,rates,j,h,a)
        r=minimize_scalar(f,bounds=(-20,20),method='bounded',options={'xatol':1e-10})
        assert r.success
        best=max(best,-r.fun)
      assert close(best,fitted['value'],1e-8),(best,fitted)
      # fixed a=0 recovers precisely the top-two second moments for lambda>gamma
      S=sorted((score,j,h) for score,j,h in
               [(direct_loglike(data,k,rates,j,h,0.),j,h) for j,h in combinations(range(k),2)])
      pair=moment_gap_at_origin(data,k,rates)
      assert pair==(S[-1][1],S[-1][2])
      count+=1
    return count

def nested_rank_checks():
    rng=Random(988);count=0
    for _ in range(60):
      m=rng.randint(2,7)
      k=[rng.randint(3,7) for _ in range(m)]
      rates=Rates(4,1)
      data=[[(rng.randrange(kk),rng.uniform(.1,5)) for _ in range(12)] for kk in k]
      previous=set()
      from itertools import combinations
      for s in range(m+1):
        fit=fit_rank(data,k,rates,s)
        gs=fit['all_gains']
        brute=max(sum(gs[i] for i in I) for I in combinations(range(m),s))
        assert close(fit['gain'],brute)
        now=set(fit['selected'])
        assert previous<=now
        previous=now
        count+=1
    return count

def free_anchor_selection_fixture():
    rates=Rates(1.01,1.0)
    data=[(0,1.),(1,2.),(2,3.)]
    a=fit_line(data,3,rates)
    assert moment_gap_at_origin(data,3,rates)==(1,2)
    assert len(a["pairs"])==1 and a["pairs"][0][:2]==(0,2)
    scores={tuple((j,h)):v for v,j,h,x in a["all"]}
    assert scores[(0,2)]-max(scores[(0,1)],scores[(1,2)])>1.25
    return a["pairs"][0]

def model_consistency():
    rates=Rates(4,1);k=5;true=(1,3);a=.85
    reps=[]
    for n in [100,1000,5000]:
        d=sample_line(n,k,rates,*true,a,seed=62)
        r=fit_line(d,k,rates)
        estimated_pair=tuple(sorted(r['pairs'][0][:2]))
        reps.append((n,estimated_pair,round(abs(r['pairs'][0][2]) - abs(a),3)))
    assert reps[-1][1]==true and abs(reps[-1][2])<0.06,reps
    return reps

if __name__=='__main__':
    a=exact_energy_checks()
    b=normalization_checks()
    c=exact_ll_and_derivatives()
    d=brute_global_checks()
    e=nested_rank_checks()
    f=model_consistency()
    fixture=free_anchor_selection_fixture()
    print({'exact_energy':a,'normalization_quadratures':b,'score_gradient_fisher':c,
           'independent_scipy_global_mle':d,'brute_force_nested_ranks':e,'consistency_examples':f,'free_anchor_changes_optimum':fixture})
