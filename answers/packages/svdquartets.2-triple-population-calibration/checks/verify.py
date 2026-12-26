#!/usr/bin/env python3
"""Independent exact checks; not a substitute for the general proof.

The stochastic check derives ordinary JC pruning polynomials from root/ancestor
state sums and integrates each monomial against the two coalescent histories.
It does not use the proposed coalescent moment formulas to build the law.
"""
from __future__ import annotations
from fractions import Fraction as Q
from itertools import product
from math import isqrt
from pathlib import Path
import importlib.util
import json
import sympy as sp

ROOT = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location("calibrate",ROOT/"tools/calibrate.py")
cal = importlib.util.module_from_spec(spec)
spec.loader.exec_module(cal)


def rational_sqrt(x):
    a,b = isqrt(x.numerator),isqrt(x.denominator)
    assert a*a == x.numerator and b*b == x.denominator
    return Q(a,b)


def moments(a,u,v):
    return a*u*u,a*v*v,2*a*a*u*v*v/(1+a)


def law_from_moments(x,z,y,i,j,k):
    if i == j == k:
        return (1+3*x+6*z+6*y)/64
    if i == j:
        return (1+3*x-2*z-2*y)/64
    if i == k or j == k:
        return (1-x+2*z-2*y)/64
    return (1-x-2*z+2*y)/64


def pruning_polynomial(obs):
    U,V = sp.symbols("U V")
    def jc(q,i,j):
        return (1+3*q)/4 if i == j else (1-q)/4
    i,j,k = obs
    p = sum(jc(V/U,r,h)*jc(U,h,i)*jc(U,h,j)*jc(V,r,k)/4
            for r,h in product(range(4),repeat=2))
    poly = sp.Poly(sp.expand(p),U,V)
    return {tuple(m):Q(int(c.p),int(c.q)) for m,c in poly.terms()}


def integrated_pattern(c,u,v,obs,polys):
    def early(k,l):
        return u**k*v**l*Q(c,c+k)*(1-(v/u)**(c+k))*Q(c,c+l)
    def late(k,l):
        return (v/u)**c*v**(k+l)*Q(3*c,3*c+k+l)*Q(c,c+l)
    a,b,d = obs
    e = sum(w*early(*m) for m,w in polys[obs].items())
    late_sum = Q(0)
    for permutation in [(a,b,d),(a,d,b),(b,d,a)]:
        late_sum += sum(w*late(*m) for m,w in polys[permutation].items())/3
    return e+late_sum


def main():
    grid = sorted({Q(i,d) for d in range(2,9) for i in range(1,d)})
    image_checks = 0
    for a in grid:
        for u in grid+[Q(1)]:
            for v in grid+[Q(1)]:
                if v > u:
                    continue
                x,z,y = moments(a,u,v)
                assert cal.feasible(x,z,y)
                R = y*y/(x*z*z)
                d = rational_sqrt(1-R)
                A = (1-d)/(1+d)
                assert (A,rational_sqrt(x/A),rational_sqrt(z/A)) == (a,u,v)
                image_checks += 1

    # Source-model check by explicit coalescent integration of ordinary pruning.
    all_obs = list(product(range(4),repeat=3))
    polys = {obs:pruning_polynomial(obs) for obs in all_obs}
    integrated_checks = 0
    for c in [1,2,3,7]:
        for u,v in [(Q(1),Q(1)),(Q(1),Q(1,2)),(Q(3,4),Q(1,4)),
                    (Q(1,2),Q(1,2)),(Q(2,3),Q(1,2))]:
            a = Q(c,c+2)
            x,z,y = moments(a,u,v)
            law = {obs:integrated_pattern(c,u,v,obs,polys) for obs in all_obs}
            assert sum(law.values()) == 1 and min(law.values()) > 0
            assert sum(p*cal.pair_feature(i,j) for (i,j,k),p in law.items()) == x
            assert sum(p*cal.pair_feature(i,k) for (i,j,k),p in law.items()) == z
            assert sum(p*cal.third_feature(i,j,k) for (i,j,k),p in law.items()) == y
            for (i,j,k),p in law.items():
                assert p == law_from_moments(x,z,y,i,j,k)
                integrated_checks += 1

    # Check infeasible points, both image boundaries, and exact leaf attenuation.
    rejects = [(Q(0),Q(0),Q(0)),(Q(1,2),Q(1,4),Q(1,100)),
               (Q(1,2),Q(1,4),Q(1,2)),(Q(1,4),Q(1,2),Q(1,10))]
    assert all(not cal.feasible(*p) for p in rejects)
    local_channel_checks = 0
    def jc(r,i,j):
        return (1+3*r)/4 if i == j else (1-r)/4
    for ra,rb,rc in [(Q(1,2),Q(2,3),Q(3,4)),(Q(0),Q(1),Q(1,3))]:
        for i,j,k in all_obs:
            observed = sum(jc(ra,i,a)*jc(rb,j,b)*jc(rc,k,c)*cal.third_feature(a,b,c)
                           for a,b,c in all_obs)
            assert observed == ra*rb*rc*cal.third_feature(i,j,k)
            local_channel_checks += 1

    # Deterministic error boxes: evaluate all corners against exact interval.
    box_checks=0
    for a,u,v in [(Q(1,2),Q(3,4),Q(1,2)),(Q(2,3),Q(1),Q(2,3))]:
        x,z,y=moments(a,u,v)
        eps=min(x,z,y)/10
        box=cal.ratio_box(x,z,y,eps)
        lo,hi=Q(box["lower_exact"]),Q(box["upper_exact"])
        for xx,zz,yy in product((x-eps,x+eps),(z-eps,z+eps),(y-eps,y+eps)):
            assert lo <= yy*yy/(xx*zz*zz) <= hi
            box_checks+=1
    report={"rational_image_inverse_cases":image_checks,
            "ordinary_pruning_coalescent_pattern_checks":integrated_checks,
            "local_channel_contrast_checks":local_channel_checks,
            "error_box_corners":box_checks,"infeasible_regressions":len(rejects)}
    print(json.dumps(report,indent=2))


if __name__ == "__main__":
    main()
