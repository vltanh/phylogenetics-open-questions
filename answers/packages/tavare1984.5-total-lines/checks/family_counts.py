"""Certified finite-horizon family counts in the neutral constant-size coalescent."""
import argparse
from fractions import Fraction as F

def rate(b,theta):
    return b*(b-1+theta)/2

def active_law(n,theta,time,tolerance):
    """Uniformize the pure death chain, stopped at one, with rational Poisson weights."""
    if n<1 or theta<0 or time<0 or not 0<tolerance<1:
        raise ValueError('Require n>=1, theta,time>=0, and 0<tolerance<1.')
    if n==1:
        return [F(0),F(1)],F(0),0
    high=rate(n,theta);mu=high*time
    current=[F(0)]*(n+1);current[n]=F(1)
    total=list(current);z=mass=F(1);m=0
    while True:
        first=mass*mu/(m+1)
        if m+2>mu:
            remainder=first/(1-mu/(m+2))
            error=remainder/(z+remainder)
            if error<=tolerance:
                return [v/z for v in total],error,m
        after=list(current)
        for j in range(2,n+1):
            dec=current[j]*rate(j,theta)/high
            after[j]-=dec;after[j-1]+=dec
        current=after;mass=first;m+=1;z+=mass
        total=[v+mass*w for v,w in zip(total,current)]

def marked_law(n,theta,active):
    """Combine the active count with independent freeze marks at the removed ranks."""
    marks=[F(1)];law=[F(0)]*(n+1)
    for j in range(n,0,-1):
        for k,p in enumerate(marks):
            law[j+k]+=active[j]*p
        if j>1:
            q=theta/(j-1+theta)
            marks=[(1-q)*p+q*r for p,r in zip(marks+[F(0)],[F(0)]+marks)]
    return law

def distribution(n,theta,time,tolerance=F(1,10**8)):
    a,error,steps=active_law(n,F(theta),F(time),F(tolerance))
    return marked_law(n,F(theta),a),error,steps

if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('sample',type=int);ap.add_argument('theta',type=F);ap.add_argument('time',type=F)
    ap.add_argument('--tolerance',type=F,default=F(1,10**8))
    args=ap.parse_args()
    law,err,m=distribution(args.sample,args.theta,args.time,args.tolerance)
    for k,v in enumerate(law[1:],1): print(k, f'{float(v):.12g}')
    print('Certified total-variation error bound (exact)',err,'after',m,'Poisson steps')
