#!/usr/bin/env python3
"""Exact rational certificates for the symmetric CFN mixture family.

No nonlinear optimizer is used. A monotone cubic is bracketed rationally.
Returned radius is a rational lower bound in ordinary 16-pattern Euclidean norm.
An inconclusive certificate is never returned as a topology theorem.
"""
from fractions import Fraction as F
from math import isqrt
import argparse
import json


def cubic(D, v):
    return v**3 + (1-D)*v


def objective(x, y, z, D, v, w):
    return 2*(v-x)**2 + 2*(w-y)**2 + 2*(w-z)**2 + (v*v-D)**2


def sq_interval(lo, hi):
    return (0 if lo <= 0 <= hi else min(lo*lo, hi*hi), max(lo*lo, hi*hi))


def sqrt_bounds(q, bits=80):
    assert q >= 0
    scale = 1 << bits
    n = isqrt(q.numerator*scale*scale // q.denominator)
    lo = F(n, scale)
    return lo, lo if lo*lo == q else F(n+1, scale)


def analyze(r, s, u, bits=80):
    r, s, u = F(r), F(s), F(u)
    if not all(0 < x < 1 for x in (r, s, u)):
        raise ValueError("Each fidelity must lie strictly between 0 and 1.")
    A, B, C = r*s, u*(r*r+s*s)/2, u*r*s
    D, tau = A*A, C*C/2
    if B <= A:
        x,y,z = A,B,C
        w = (B+C)/2
        vlo = vhi = A
        Wlo = Whi = (B-C)**2
        topologies = ["12|34"] if B < A else ["12|34", "13|24"]
    else:
        x,y,z = B,A,C
        w = (A+C)/2
        vlo,vhi = A,F(1)
        for _ in range(bits):
            mid = (vlo+vhi)/2
            if cubic(D,mid) <= B:
                vlo = mid
            else:
                vhi = mid
        p0,p1 = sq_interval(vlo-B,vhi-B)
        q0,q1 = sq_interval(vlo*vlo-D,vhi*vhi-D)
        Wlo = 2*p0+q0+(A-C)**2
        Whi = min(objective(B,A,C,D,vlo,w),objective(B,A,C,D,vhi,w))
        topologies = ["13|24"]
    certified = Whi < tau
    radius = F(0)
    lower_other_loss = None
    if certified and x > y:
        k,delta = 2*(1-D),vlo-w
        assert delta > 0
        g = min(2*(x-y)*delta,k*delta*delta/(k+4))
        lower_other_loss = min(tau,Wlo+g)
        _,fit_upper = sqrt_bounds(Whi,bits)
        other_lower,_ = sqrt_bounds(lower_other_loss,bits)
        radius = max(F(0),(other_lower-fit_upper)/8)
    return {
        "status": "certified" if certified else "not certified",
        "nearest_topologies": topologies if certified else [],
        "candidate_topologies": topologies,
        "scope": "Equal CFN mixture with pendants (r,s,r,s)/(s,r,s,r), common internal u.",
        "moderate_contrast": r*r+s*s < 3*r*s,
        "threshold_internal_fidelity": str(2*A/(r*r+s*s)),
        "moments": {k:str(v) for k,v in zip(("A","B","C","D"),(A,B,C,D))},
        "within_moment_bracket": [str(vlo),str(vhi)],
        "cross_moment": str(w),
        "pendant_fidelity_approx": float((vlo+vhi)/2)**0.5,
        "internal_fidelity_approx": float(2*w/(vlo+vhi)),
        "minimum_squared_site_distance_bracket": [str(Wlo/16),str(Whi/16)] if certified else None,
        "competing_moment_loss_lower_bound": str(lower_other_loss) if lower_other_loss is not None else None,
        "strict_site_euclidean_noise_radius": str(radius),
        "noise_radius_approx": float(radius),
        "arithmetic": "Rational bounds; floating-point coordinates are display approximations only.",
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("r", nargs="?", default="4/5")
    parser.add_argument("s", nargs="?", default="2/5")
    parser.add_argument("u", nargs="?", default="124587/128000")
    parser.add_argument("--bits",type=int,default=80)
    args = parser.parse_args()
    if args.bits < 8:
        parser.error("--bits must be at least 8")
    print(json.dumps(analyze(args.r,args.s,args.u,args.bits),indent=2))


if __name__ == "__main__":
    main()
