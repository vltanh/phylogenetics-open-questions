#!/usr/bin/env python3
"""Conservative, branch-length-independent bipartition-cover sample cap.

This is a candidate-space cover bound, not a species-topology accuracy guarantee.
Python Decimal.ln is correctly rounded; adjacent representable values and outward
rounding of divisions make the reported ceiling conservative.
"""
from decimal import Decimal, localcontext, ROUND_FLOOR, ROUND_CEILING, ROUND_HALF_EVEN
from fractions import Fraction
from math import comb
import argparse,json

def clade_floor(n):
    if n<4: raise ValueError('n must be at least 4')
    m=n//2
    return Fraction(4 if n%2==0 else 2,(m+2)*comb(2*m,m))

def sample_cap(n,delta=Fraction(1,20),precision=80):
    delta=Fraction(delta)
    if not 0<delta<1: raise ValueError('delta must lie strictly between 0 and 1')
    rho=clade_floor(n)
    with localcontext() as c:
        c.prec=precision
        c.rounding=ROUND_FLOOR
        rho_lower=Decimal(rho.numerator)/Decimal(rho.denominator)
        c.rounding=ROUND_CEILING
        ratio_upper=Decimal((n-3)*delta.denominator)/Decimal(delta.numerator)
        c.rounding=ROUND_HALF_EVEN
        log_upper=ratio_upper.ln().next_plus()
        c.rounding=ROUND_CEILING
        cap=int((log_upper/rho_lower).to_integral_value(rounding=ROUND_CEILING))
    return {'taxa':n,'failure_tolerance':str(delta),'clade_probability_floor':str(rho),
            'sufficient_loci':cap,'guarantee':'Bipartition cover under independent exact MSC gene trees',
            'bound':'(n-3)*exp(-k*rho) <= delta','decimal_precision':precision}

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('n',type=int)
    p.add_argument('--delta',default='1/20')
    a=p.parse_args()
    print(json.dumps(sample_cap(a.n,Fraction(a.delta)),indent=2))
