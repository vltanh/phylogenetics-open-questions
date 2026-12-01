#!/usr/bin/env python3
"""Exact-formula evaluator for the three-taxon star posterior limit.

Numerical evaluation uses ordinary floating-point root finding; returned values
are not certified interval enclosures. The mathematical formula is exact.
"""
from __future__ import annotations
import argparse,json,math
import numpy as np
from scipy.optimize import brentq
from scipy.special import log_ndtr, logsumexp, erfcx

LOG2PI=math.log(2*math.pi)

def log_h(z: float) -> float:
    z=float(z)
    # erfcx avoids cancellation between z^2/2 and log Phi(z) for negative z.
    return math.log(float(erfcx(-z/math.sqrt(2))))-math.log(2) if z<0 else z*z/2+float(log_ndtr(z))

def inv_log_h(y: float) -> float:
    lo,hi=-1.0,1.0
    while log_h(lo)>y:
        lo*=2
        if not math.isfinite(lo): raise ValueError('inverse underflow: use higher precision')
    while log_h(hi)<y:
        hi*=2
        if not math.isfinite(hi): raise ValueError('inverse overflow: use higher precision')
    return brentq(lambda z:log_h(z)-y,lo,hi,xtol=5e-14,rtol=1e-14)

def log_h_derivative(z:float)->float:
    # log derivative m(z)=d log H(z)/dz; use a Mills expansion in the far tail.
    z=float(z)
    if z < -30:
        t=-z; inv=1/t
        return inv-2*inv**3+10*inv**5-74*inv**7+706*inv**9
    return z+math.exp(-z*z/2-LOG2PI/2-float(log_ndtr(z)))

def forward(z,weights=(1,1,1)):
    z=np.asarray(z,dtype=float); weights=np.asarray(weights,dtype=float)
    if z.shape!=(3,) or weights.shape!=(3,) or np.any(weights<=0):
        raise ValueError('three coordinates and three positive weights required')
    if abs(float(z.sum()))>1e-8: raise ValueError('scores must sum to zero')
    logs=np.array([log_h(x) for x in z])+np.log(weights)
    return np.exp(logs-logsumexp(logs))

def inverse(p,weights=(1,1,1)):
    p=np.asarray(p,dtype=float); weights=np.asarray(weights,dtype=float)
    if p.shape!=(3,) or weights.shape!=(3,) or np.any(p<=0) or np.any(weights<=0):
        raise ValueError('three positive probabilities and weights required')
    if not np.isclose(p.sum(),1,rtol=0,atol=1e-12): raise ValueError('probabilities must sum to one')
    a=np.log(p)-np.log(weights)
    low=log_h(0)-float(max(a)); high=log_h(0)-float(min(a))
    def root(t):return sum(inv_log_h(t+x) for x in a)
    if high-low<1e-14:t=(low+high)/2
    else:t=brentq(root,low,high,xtol=5e-14,rtol=1e-14)
    z=np.array([inv_log_h(t+x) for x in a])
    return z,t,(low,high)

def density(p,weights=(1,1,1)):
    """Density with respect to dp1 dp2, p3=1-p1-p2."""
    z,t,bracket=inverse(p,weights)
    m=np.array([log_h_derivative(x) for x in z])
    if np.any(m<=0):raise ArithmeticError('loss of positivity: use higher precision')
    det=float(np.prod(p))*(m[0]*m[1]+m[0]*m[2]+m[1]*m[2])
    gaussian=math.exp(-float(z@z)/3)/(math.pi*math.sqrt(3))
    return dict(density=gaussian/det,scores=z.tolist(),log_scale=t,
                log_scale_bracket=bracket,jacobian=det)

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('p',nargs=3,type=float)
    parser.add_argument('--weights',nargs=3,type=float,default=[1,1,1])
    args=parser.parse_args()
    print(json.dumps(density(args.p,args.weights),indent=2))
