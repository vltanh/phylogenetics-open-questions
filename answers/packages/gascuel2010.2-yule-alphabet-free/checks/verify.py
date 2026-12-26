#!/usr/bin/env python3
"""Independent finite Fitch-event checks and exact rectangle certificates.

Numeric Yule ODE integration is an optional diagnostic (not a proof).
The exact core needs only Python's standard library.
"""
import json
from fractions import Fraction as F
from itertools import combinations


def join(a,b):
    return a&b if a&b else a|b


def exact_checks():
    count=0
    for r in range(2,7):
        for s in range(r):
            bit=1<<s
            for a in range(1,1<<r):
                for b in range(1,1<<r):
                    c=join(a,b)
                    wrong=lambda x: (x & bit)==0
                    bad=lambda x: x!=bit
                    assert (not wrong(c)) or (bad(a) and bad(b))
                    assert (not bad(c)) or wrong(a) or wrong(b) or (bad(a) and bad(b))
                    count+=1
    rhos=[]
    for k in range(101):
        y=F(k,600)  # 0<=y<=1/6
        rho=y/F(3)-y*y
        x=y/F(3)
        assert F(0)<=rho<=F(1,36)
        assert rho+y*y-x==0
        assert rho+2*x+y*y-y==0
        assert F(1,36)-rho==(y-F(1,6))**2
        rhos.append(str(rho))
    return {'subset_event_implications':count,'exact_barrier_cases':len(rhos),
            'boundary_rho':'1/36','boundary_failure':'1/6','status':'passed'}


def numerical_diagnostics():
    try:
        import numpy as np
        from scipy.integrate import solve_ivp
    except ImportError:
        return {'status':'not run: scipy unavailable','is_proof':False}
    rows=[]
    for r in (2,3,4):
        lam=36.; Q=np.ones((r,r))/(r-1)
        np.fill_diagonal(Q,-1.)
        masks=list(range(1,1<<r)); K=len(masks)
        idx={m:j for j,m in enumerate(masks)}
        tab=np.array([idx[join(a,b)] for a in masks for b in masks]).reshape(K,K)
        z0=np.zeros((r,K))
        for i in range(r):z0[i,idx[1<<i]]=1.
        def rhs(t,z):
            Z=z.reshape(r,K)
            B=np.zeros_like(Z)
            for i in range(r):
                np.add.at(B[i],tab.ravel(),np.outer(Z[i],Z[i]).ravel())
            # This normalization-preserving extension has the same dynamics on
            # the probability simplex, and avoids floating-point mass drift.
            return (Q@Z + lam*(B-Z*Z.sum(axis=1,keepdims=True))).ravel()
        sol=solve_ivp(rhs,(0.,2.),z0.ravel(),t_eval=np.linspace(0.,2.,201),
                      rtol=1e-10,atol=1e-12,method='DOP853')
        assert sol.success
        Z=sol.y.T.reshape(-1,r,K)
        wrong=Z[:,0,[idx[m] for m in masks if not(m&1)]].sum(axis=1)
        bad=1.-Z[:,0,idx[1]]
        assert bad.max()<=1/6+1e-8 and wrong.max()<=1/18+1e-8
        rows.append({'states':r,'max_wrong':float(wrong.max()),'max_bad':float(bad.max())})
    return {'status':'passed numerical diagnostics','is_proof':False,'cases':rows}


if __name__=='__main__':
    print(json.dumps({'exact':exact_checks(),'numerics':numerical_diagnostics(),
                      'lean_compilation': 'run separately with lake build'},indent=2))
