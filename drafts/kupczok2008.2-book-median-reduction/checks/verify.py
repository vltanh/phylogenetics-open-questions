#!/usr/bin/env python3
"""Deterministic checks of raw distance bounds and the numerical reduction."""
import json
import warnings
from pathlib import Path
import numpy as np
from book_median import Data, solve, _conic_solve, balance
from exact_verify import run as exact_run


def independent_loss(D,j,x,y):
    ans=0.
    for w,k,xi,yi in zip(D.weight,D.page,D.x,D.y):
        normal=np.linalg.norm(y-yi) if k==j else np.linalg.norm(y)+np.linalg.norm(yi)
        ans+=w*np.sqrt(float((x-xi)@(x-xi))+normal*normal)
    return ans


def run():
    rng=np.random.default_rng(2008002)
    bound_trials=1200
    worst_lower=0.
    worst_upper=0.
    for it in range(bound_trials):
        n,d,m,k=7,2,3,4
        xs=rng.normal(size=(n,d)); ys=rng.normal(size=(n,m))
        ps=rng.integers(k,size=n); ws=rng.uniform(.1,3,size=n)
        x0=rng.normal(size=d)
        if it%3==0: xs[0]=x0; ys[0]=0
        D=Data(xs,ys,ps,ws,tuple(range(k)))
        u=rng.normal(size=d);v=rng.normal(size=m);j=it%k
        radii=np.sqrt(np.sum((xs-x0)**2,axis=1)+np.sum(ys**2,axis=1))
        q=np.divide(ws,radii,out=np.zeros(n),where=radii!=0)
        g=np.sum(q[:,None]*(x0-xs),axis=0)
        P=np.sum((q*(ps==j))[:,None]*ys,axis=0)
        B=np.sum(q[ps!=j]*np.linalg.norm(ys[ps!=j],axis=1))
        a=np.sum(ws[radii==0]); C=np.sum(q)/2
        base=ws@radii
        lower=base+g@u-P@v+B*np.linalg.norm(v)+a*np.sqrt(u@u+v@v)
        actual=independent_loss(D,j,x0+u,v)
        upper=lower+C*(u@u+v@v)
        worst_lower=max(worst_lower,lower-actual)
        worst_upper=max(worst_upper,actual-upper)
        assert lower<=actual+2e-11 and actual<=upper+2e-11
        b=balance(D,x0)["slope"]
        assert sum(s<-1e-10 for s in b.values())<=1
    experiments=[]
    worst_gap=0.
    reduced_calls=0;exhaustive_calls=0
    with warnings.catch_warnings():
        warnings.simplefilter("ignore")
        for it in range(120):
            d=it%3+1;m=(it//3)%3+1;k=(it//9)%6+2;n=k*2+3
            xs=rng.normal(size=(n,d));ys=rng.uniform(.1,3,size=(n,m))
            if it%4==0: ys=rng.normal(size=(n,m))
            ps=rng.integers(k,size=n);ws=rng.uniform(.2,2,size=n)
            if it%3==0: ws[ps==0]*=7
            if it%5==0:
                xs[0]=0;ys[0]=0;ws[0]=sum(ws)*1.5
            if it%7==0:ws[-1]=0
            D=Data(xs,ys,ps,ws,tuple(range(k+1)))
            ans=solve(D)
            exhaustive=[_conic_solve(D,j) for j in D.labels]
            ref=min(independent_loss(D,j,r["x"],r["y"]) for j,r in zip(D.labels,exhaustive))
            value=independent_loss(D,ans["page"],ans["x"],ans["y"])
            gap=abs(value-ref)
            worst_gap=max(worst_gap,gap)
            assert gap<=3e-6*max(1.,abs(ref)), (it,gap,ans)
            assert ans["socp_calls"]<=2
            reduced_calls+=ans["socp_calls"];exhaustive_calls+=len(D.labels)
            experiments.append(ans["socp_calls"])
    zeroD=Data.from_dict({"spine":[[0],[4]],"normal":[[1],[2]],"page":[0,1],"weight":[0,0]})
    zeroans=solve(zeroD)
    assert zeroans["socp_calls"]==0 and zeroans["objective"]==0
    return {"status":"passed","seed":2008002,"exact":exact_run(),
        "raw_bound_trials":bound_trials,"worst_lower_violation":worst_lower,
        "worst_upper_violation":worst_upper,"random_socp_samples":len(experiments),
        "spine_only":experiments.count(1),"one_page_needed":experiments.count(2),
        "maximum_absolute_objective_discrepancy":worst_gap,
        "reduction_socp_calls":reduced_calls,"all_page_reference_calls":exhaustive_calls,
        "note":"Numerical experiments corroborate the formulas; exact checks and proofs supply certificates. Formal verification is recorded separately in VERIFICATION.md."}

if __name__=="__main__":
    report=run()
    output=Path(__file__).with_name("verification.json")
    output.write_text(json.dumps(report,indent=2)+"\n")
    print(json.dumps(report,indent=2))
