#!/usr/bin/env python3
"""Independent scalar checks and restricted-projection diagnostics.

No finite diagnostic is represented as a proof of convergence in full Wald space.
Requires numpy, scipy, sympy and mpmath. Results are deterministic.
"""
from __future__ import annotations
import json
import math
from pathlib import Path

import mpmath as mp
import numpy as np
import sympy as sp
from scipy.integrate import solve_ivp
from scipy.optimize import brentq


def rapid(r):
    return (math.log1p(r) - math.log1p(-r)) / 2


def normal(r):
    return -math.log1p(-r * r) / 2


def pursuit(r, s):
    return (1-r*r)/(1+r*r) * (rapid(s)-rapid(r)+r*(normal(s)-normal(r)))


def project_pair(r, s, alpha):
    """Projection restricted to the pair correlation curve, on the endpoint interval."""
    if abs(r-s) < 1e-15:
        return (r+s)/2
    A = (1-alpha)*rapid(r)+alpha*rapid(s)
    C = (1-alpha)*normal(r)+alpha*normal(s)
    def score(z):
        return rapid(z)-A+z*(normal(z)-C)
    lo, hi = sorted((r, s))
    assert score(lo) <= 2e-15 and score(hi) >= -2e-15
    return brentq(score, lo, hi, xtol=5e-324, rtol=1e-15)


def finite_front(k, b, T=0.25):
    x, y = np.zeros(2), np.array([b, 2*b])
    for j in range(int(k*T)):
        alpha = 1/(k-j)
        xn = np.array([project_pair(x[i], y[i], alpha) for i in range(2)])
        yn = np.array([project_pair(x[i], y[i], 1-alpha) for i in range(2)])
        x, y = xn, yn
    return np.r_[x,y]


def main():
    # Differentiate the raw logarithmic tangent-projection formula independently.
    r, s, t = sp.symbols('r s t', real=True)
    ar = (sp.log(1+r)-sp.log(1-r))/2
    cr = -(sp.log(1+r)+sp.log(1-r))/2
    aa = (sp.log(1+s)-sp.log(1-s))/2
    cc = -(sp.log(1+s)+sp.log(1-s))/2
    raw = ((1-r)*sp.log((1+s)/(1+r))-(1+r)*sp.log((1-s)/(1-r))) \
          * (1-r*r)/(2*(1+r*r))
    d_r = sp.diff(raw,r).subs(r,0)
    d_s = sp.diff(raw,s).subs(r,0)
    assert sp.simplify(d_r-(-1+cc)) == 0
    assert sp.simplify(d_s-1/(1-s*s)) == 0
    assert sp.diff((1+r*r)/(1-r*r)**2,r).subs(r,0) == 0

    mp.mp.dps = 100
    cases = 0
    min_wedge = mp.inf
    for k in range(1,129):
        b = mp.mpf(k)/1024
        def jet(z):
            a = mp.atanh(z)
            c = -mp.log1p(-z*z)/2
            A = c*a-(a+z*c)/(1+z*z)
            return a,A
        a,A = jet(b)
        aa,AA = jet(2*b)
        for z in [b,2*b]:
            v,acc=jet(z)
            assert z*z/2 < 1+acc/v < 2*z*z
            cases += 1
        det = a*AA-aa*A
        assert det > 0
        min_wedge = min(min_wedge,det)

    b=0.125
    def rhs(t,z):
        x,y=z[:2],z[2:]
        return np.array([pursuit(x[i],y[i]) for i in range(2)] +
                        [pursuit(y[i],x[i]) for i in range(2)])/(1-t)
    sol=solve_ivp(rhs,[0,0.25],[0,0,b,2*b],rtol=1e-12,atol=1e-14)
    reference=sol.y[:,-1]
    meshes=[]
    for k in [64,128,256,512,1024]:
        value=finite_front(k,b)
        meshes.append({'k':k,'error_at_t_0_25':float(np.linalg.norm(value-reference)),
                       'left_front':value[:2].tolist()})
    assert all(meshes[i+1]['error_at_t_0_25'] < meshes[i]['error_at_t_0_25']
               for i in range(len(meshes)-1))
    result={'symbolic_checks':3,'high_precision_ratio_cases':cases,
            'high_precision_positive_wedges':128,'minimum_sampled_wedge':str(min_wedge),
            'restricted_projection_meshes':meshes,
            'scope':'Diagnostic restricted pair projections only; no full Wald convergence claim.'}
    target=Path(__file__).with_name('verification.json')
    target.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result,indent=2))


if __name__=='__main__':
    main()
