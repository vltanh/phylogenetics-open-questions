"""Exact rational finite endpoint and certified intervals for Cavender's calibration."""
from fractions import Fraction as F


def bin_cdf(n, r, p):
    if r<0:
        return F(0)
    if r>=n:
        return F(1)
    q=1-p
    mass=q**n
    total=mass
    for j in range(r):
        mass *= (n-j)*p/((j+1)*q)
        total += mass
    return total


def poisson_interval(mu, r, bits=70):
    """Enclose exp(-mu)*sum(mu^j/j!) with positive rationals; no special functions."""
    term=F(1)
    numerator=term
    for j in range(1,r+1):
        term *= mu/j
        numerator += term
    exp_term=F(1)
    partial=exp_term
    j=0
    while True:
        ratio=mu/(j+1)
        if ratio<1:
            upper=partial + exp_term*ratio/(1-ratio)
            lo,hi=numerator/upper,numerator/partial
            if hi-lo < F(1,2**bits):
                return lo,min(hi,F(1))
        j+=1
        exp_term *= mu/j
        partial += exp_term


def calibration(observed, r, printed=False):
    if observed<=0 or r<0:
        raise ValueError('a positive observed count and nonnegative integer threshold are required')
    lam=F(observed,3)
    if 3*r>=observed:
        lo,hi=poisson_interval(lam,r)
        return 'Poisson',None,(lo,hi)
    n=observed+1 if printed else (4*observed+2)//3
    value=bin_cdf(n,r,lam/n)
    return 'binomial',n,(value,value)


if __name__=='__main__':
    for m,r in [(10,3),(10,4),(12,4),(100,45)]:
        for printed in [True,False]:
            law,n,(lo,hi)=calibration(m,r,printed)
            print(m,r,'printed' if printed else 'floor model',law,n,
                  f'confidence {float((lo+hi)/2):.10f}, size {float(1-(lo+hi)/2):.10f}')
