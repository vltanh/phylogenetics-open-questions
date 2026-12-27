"""Independent direct-sum checks of both domains on exact rational inputs."""
from fractions import Fraction as F
from math import comb
from calibrate import bin_cdf, calibration, poisson_interval


def direct(n,r,p):
    return sum(F(comb(n,j))*p**j*(1-p)**(n-j) for j in range(min(r,n)+1))


def verify():
    adjacent,clipped,cells=0,0,0
    for M in range(1,25):
        lam=F(M,3)
        first=(4*M+2)//3
        m=(4*M)//3
        for r in range(M//3+5):
            lo,hi=poisson_interval(lam,r)
            last=None
            for n in range(M+1,first+10):
                value=direct(n,r,lam/n)
                assert value==bin_cdf(n,r,lam/n)
                if last is not None:
                    assert (value>last if 3*r<M else value<=last)
                    if 3*r>=M and r<n: assert value<last
                    adjacent+=1
                last=value
                if 3*r<M: assert value<lo
                else: assert value>hi
            for printed in (False,True):
                _,n,(lower,upper)=calibration(M,r,printed)
                if 3*r<M:
                    assert n==(M+1 if printed else first)
                    assert lower==upper==direct(n,r,lam/n)
                else: assert (lower,upper)==(lo,hi)
            if m!=first:
                capped=direct(m,r,F(1,4))
                after=direct(first,r,lam/first)
                assert after<=capped
                if r<=m: assert after<capped
                clipped+=1
            for n in range(m,first+4):
                high=min(F(1,4),lam/n)
                low=lam/(n+1)
                inner=(low+high)/2
                assert int(lam/inner)==n
                assert direct(n,r,high)<=direct(n,r,inner)
                cells+=1
    return adjacent,clipped,cells


def verify_rates():
    for M,r in [(3,1),(6,2),(12,4),(10,3),(13,6)]:
        mu=F(M,3)
        lo,hi=poisson_interval(mu,r,100)
        plo,phi=poisson_interval(mu,r-1,100)
        pm=((lo+hi)-(plo+phi))/2
        if M==3*r:
            target=mu*mu*pm/12
            order=2
        else:
            target=mu*(r-mu)*pm/2
            order=1
        errors=[]
        for n in (60,120,240,480):
            value=direct(n,r,mu/n)
            scaled=(value-(lo+hi)/2)*n**order
            errors.append(abs(scaled-target))
        assert all(y<x for x,y in zip(errors,errors[1:]))
        assert errors[-1]<F(1,30)*abs(target)
    print('Five first- and second-order coefficient checks passed.')


if __name__=='__main__':
    a,b,c=verify()
    print(a,'adjacent comparisons,',b,'capped comparisons and',c,'floor-cell comparisons passed.')
    verify_rates()
