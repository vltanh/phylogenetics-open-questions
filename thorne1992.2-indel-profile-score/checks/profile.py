#!/usr/bin/env python3
"""Exact scale-orbit evaluator; numerical physical-coordinate helper.

The signed recurrence is a likelihood calculation, never a sampler. This file
is a transparent research prototype, not a production global optimizer.
"""
from fractions import Fraction as F
from math import exp,log
import argparse
from verify import kernel, prod


def physical(r,b,e):
    if not 0<b<r<1 or not 0<e<1:raise ValueError('Require 0<b<rho<1 and 0<e<1')
    u=(r-b)/(r*(1-b));p=exp(log(u)/(1-r))
    return {'rho':r,'b':b,'survival':p,'e':e,'C':r*p*(1-b)*e,
            'mu_t':-log(u)/(1-r),'lambda_t':-r*log(u)/(1-r)}


def orbit(r,b,c,s):
    a=r-(r+1)*b
    bn=s*b;cn=s*s*c;rn=(s*s*a+s*b)/(1-s*b)
    if not 0<bn<rn<1:return None
    un=(rn-bn)/(rn*(1-bn));pn=exp(log(un)/(1-rn))
    en=cn/(rn*pn*(1-bn))
    if not 0<en<1:return None
    return {'rho':rn,'b':bn,'C':cn,'e':en,'survival':pn}


def scale_ratio(N,r,b,s):
    a=r-(r+1)*b
    return s**N*(1-2*b*s-a*s*s)/((1-r)*(1-b))


def corrective_step(N,r,b,e,initial=0.1,max_halvings=60):
    point=physical(r,b,e)
    score=N*(1-r)-2*r
    if score==0:return {'status':'already length-calibrated','point':point}
    direction=1 if score>0 else -1
    step=initial
    for _ in range(max_halvings):
        s=1+direction*step
        candidate=orbit(r,b,point['C'],s)
        ratio=scale_ratio(N,r,b,s)
        if candidate is not None and ratio>1:
            return {'status':'likelihood increased','scale':s,'likelihood_ratio':ratio,
                    'point':candidate}
        step/=2
    return {'status':'floating-point resolution limit','point':point}

if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--total-length',type=int,default=12)
    ap.add_argument('--rho',type=float,default=0.7)
    ap.add_argument('--b',type=float,default=0.2)
    ap.add_argument('--e',type=float,default=0.6)
    args=ap.parse_args()
    print(corrective_step(args.total_length,args.rho,args.b,args.e))
