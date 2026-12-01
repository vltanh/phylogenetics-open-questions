#!/usr/bin/env python3
"""Exact rational phase decisions; radical roots/times displayed approximately."""
import argparse
from fractions import Fraction as F
import json
import math

def polynomial(a,b,beta,z):
    return a*a+(2*a*b-beta*(b-a)**2)*z+b*b*z*z

def approximate(out,label,calculate,strictly_positive=False):
    """Display failure must never discard an exact phase decision."""
    try:
        value=calculate()
        values=value if isinstance(value,list) else [value]
        if not all(math.isfinite(x) for x in values):
            raise ValueError("non-finite display value")
        if strictly_positive and not all(x>0 for x in values):
            raise ValueError("positive display value underflowed or rounded to zero")
        return value
    except (ArithmeticError,ValueError):
        out.setdefault("display_warnings",[]).append(
            f"{label} unavailable in floating-point arithmetic; returned null. "
            "Exact phase decisions are unaffected.")
        return None

def approximate_roots(a,b,K,disc):
    hi=(float(K)+math.sqrt(float(disc)))/(2*float(b*b))
    lo=float(a*a)/(float(b*b)*hi)  # Avoid subtracting nearly equal radicals.
    if not 0<lo<hi:
        raise ValueError("positive ordered roots not representable")
    return [lo,hi]

def classify(a,b,p,beta):
    if not (0<=a<b and 0<p<1 and beta>0):
        raise ValueError("Require 0<=a<b, 0<p<1, beta>0.")
    z0=(1-p)/p
    gap=b-a
    h0=polynomial(a,b,beta,z0)
    out=dict(a=str(a),b=str(b),p_slow=str(p),beta=str(beta),
        mean_rate=str(p*a+(1-p)*b),z0=str(z0),H_z0=str(h0),
        positive_time_sign_changes=0,positive_time_zeros=[],
        zero_at_time_zero=(h0==0),
        coordinate="eigenvalue-scaled t; JC69 distance=3t/4")
    if a==0:
        out["phase"]="convex_then_concave" if z0>beta else "concave"
        if z0>beta:
            out["positive_time_sign_changes"]=1
            out["positive_time_zeros"]=[approximate(out,"Positive crossing time",
                lambda: math.log(float(z0/beta))/float(b),strictly_positive=True)]
        return out
    if beta*gap*gap<=4*a*b:
        out["phase"]="convex"
        if beta*gap*gap==4*a*b and z0>a/b:
            out["positive_time_zeros"]=[approximate(out,"Positive tangency time",
                lambda: math.log(float(z0/(a/b)))/float(gap),strictly_positive=True)]
            out["zero_type"]="tangency; no sign change"
        return out
    K=beta*gap*gap-2*a*b
    disc=K*K-4*a*a*b*b
    out["root_formula"]=dict(K=str(K),discriminant=str(disc),
        denominator=str(2*b*b),lower="(K-sqrt(discriminant))/denominator",
        upper="(K+sqrt(discriminant))/denominator")
    # All phase and change-count decisions precede optional numerical displays.
    vertex=K/(2*b*b)
    if h0<0 or (h0==0 and z0>vertex):
        out["phase"]="concave_then_convex"
        out["positive_time_sign_changes"]=1
    elif h0>0 and z0>vertex:
        out["phase"]="convex_then_concave_then_convex"
        out["positive_time_sign_changes"]=2
    else:
        out["phase"]="convex"
    roots=approximate(out,"Root approximations",lambda: approximate_roots(a,b,K,disc))
    out["roots_approx"]=roots
    count=out["positive_time_sign_changes"]
    if roots is None:
        out["positive_time_zeros"]=[None]*count
        if count:
            out.setdefault("display_warnings",[]).append(
                "Positive crossing times returned null because their root "
                "approximations are unavailable; the exact change count is preserved.")
    elif count:
        lo,hi=roots
        crossed=[lo] if count==1 else [hi,lo]
        out["positive_time_zeros"]=[approximate(out,"Positive crossing time",
            lambda root=root: math.log(float(z0)/root)/float(gap),
            strictly_positive=True) for root in crossed]
    D=beta*gap*gap*z0
    out["sufficient_convex_tail_time_approx"]=approximate(out,"Convex-tail time",
        lambda: max(0.,math.log(float(D/(a*a)))/float(gap)))
    return out

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--a",type=F,default=F(1,10))
    parser.add_argument("--b",type=F,default=F(2))
    parser.add_argument("--p",type=F,default=F(10,19))
    parser.add_argument("--beta",type=F,default=F(1))
    x=parser.parse_args()
    print(json.dumps(classify(x.a,x.b,x.p,x.beta),indent=2))

if __name__=="__main__":
    main()
