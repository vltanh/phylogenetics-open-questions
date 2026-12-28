#!/usr/bin/env python3
"""Independent rational interpolation, physical-model and collision checks."""
import json
from collections import Counter
from decimal import Decimal, localcontext
from fractions import Fraction as F
from math import exp, log
from pathlib import Path
from recover import response, coefficients, interpolate, recover_from_coefficients, equal_radius_witness, decimal

counts = Counter()


def check(condition, group):
    assert condition, group
    counts[group] += 1


def eval_poly(co, x):
    total = F(0)
    for c in reversed(co):
        total = total*x+c
    return total


# Two independent constructions: direct model evaluations and Newton interpolation.
for k in [2,3,4,5,8,21,31]:
    for u,a,b in [(F(4,5),F(9,10),F(3,4)), (F(19,20),F(7,8),F(4,5)),
                  (F(3,5),F(2,3),F(1,2)), (F(9,10),F(9,10),F(9,10))]:
        xs = [F(i+1,k+2) for i in range(k+1)]
        ys = [response(k,u,a,b,z) for z in xs]
        co = interpolate(xs,ys)
        check(co == coefficients(k,u,a,b), "exact interpolation")
        for z in [F(0),F(1,17),F(3,7),F(9,10),F(1)]:
            check(eval_poly(co,z) == response(k,u,a,b,z), "held-out exact model evaluation")
        with localcontext() as ctx:
            ctx.prec = 110
            recovered = recover_from_coefficients(k,co,precision=110)
            target = list(map(decimal,(u,max(a,b),min(a,b))))
            # Square roots at equal pendants lose roughly half the working precision.
            check(max(abs(x-y) for x,y in zip(recovered,target)) < Decimal("1e-48"), "inverse recovery")
        # Full path-length expression of Eq. (4), independently using exp/log.
        z = F(9,10)
        r,t,aa,bb = [-.75*log(float(x)) for x in (z,u,a,b)]
        ff = lambda d: ((1+3*exp(-4*d/3))/4)**k
        direct = 2*(ff(r+t+aa)+ff(r+t+bb)-ff(r+t+aa+bb))/(3-ff(aa+bb))
        check(abs(direct-float(response(k,u,a,b,z))) < 1e-13, "physical JC model")

# Every positive k has the rigorously proved rational bracket; independent bisection
# confirms the actual rational forward model at representative practical k values.
for k in range(1,65):
    z = F(9,10)
    target = response(k,z,z,z,z)
    check(response(k,F(2,5),F(19,20),F(81,95),z) < target <
          response(k,F(9,10),F(19,20),F(81,95),z), "all-k exact collision bracket")
    if k in [1,2,3,5,11,21,31,64]:
        lo,hi = equal_radius_witness(k,steps=64)
        check(response(k,lo,F(19,20),F(81,95),z) <= target <=
              response(k,hi,F(19,20),F(81,95),z), "certified rational root interval")
        check(hi-lo <= F(1,2**64), "root interval width")
        r,t,aa,bb = [-.75*log(float(x)) for x in (z,(lo+hi)/2,F(19,20),F(81,95))]
        check(min(r,t,aa,bb)>0 and r+t+aa+bb<1, "source divergence bound")
        check(abs((r+t+aa)-(r+t+bb))>1e-3, "constituent distance separation")

for i in range(1,65):
    z = F(i,65)
    check(response(1,F(9,10),F(9,10),F(9,10),z) ==
          response(1,F(16929,18860),F(19,20),F(81,95),z), "k=1 all-radius collision")

# The Rolle step uses a rational derivative identity, tested independently here.
for k in range(10):
    for a,b,w,z in [(F(1,4),F(2,3),F(-3,5),F(2,7)),
                     (F(1),F(1),F(2),F(3,4)),(F(0),F(7,8),F(3),F(9,10))]:
        num = w*(1+a*z)**(k+1)
        den = (1+b*z)**(k+1)
        nump = w*(k+1)*a*(1+a*z)**k
        denp = (k+1)*b*(1+b*z)**k
        quotient = (nump*den-num*denp)/den**2
        factored = w*(k+1)*(a-b)*(1+a*z)**k/(1+b*z)**(k+2)
        check(quotient == factored, "Rolle derivative identity")

print(json.dumps({"passed":sum(counts.values()), "categories":dict(counts)}, indent=2))
