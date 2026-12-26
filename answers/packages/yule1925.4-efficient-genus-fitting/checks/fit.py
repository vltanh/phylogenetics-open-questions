"""Finite-age Yule one-step fit and information in age/ratio coordinates. Standard library only."""
import csv
from functools import lru_cache
from math import cos, exp, expm1, fsum, log, pi, sqrt
from pathlib import Path

LOG2 = log(2)
FITS = {"Chrysomelidae":(6.28,1.925), "Cerambycinae":(4.98,1.188),
        "Snakes":(4.260,1.253), "Lizards":(4.281,1.496)}


@lru_cache
def legendre(order):
    nodes = []
    for i in range((order+1)//2):
        x = cos(pi*(i+.75)/(order+.5))
        for _ in range(32):
            a,b = 1., x
            for j in range(2,order+1):
                a,b = b,((2*j-1)*x*b-(j-1)*a)/j
            derivative = order*(x*b-a)/(x*x-1)
            new = x-b/derivative
            if abs(new-x)<3e-16:
                x = new
                break
            x = new
        weight = 2/((1-x*x)*derivative**2)
        nodes.extend([(x,weight),(-x,weight)] if x>1e-15 else [(0.,weight)])
    return nodes


def invert(a,b,c):
    det = a*c-b*b
    if det<=0:
        raise ArithmeticError("non-positive information determinant")
    return c/det,-b/det,a/det


def model(t,rho,limit=None,order=48):
    if not (t>0 and rho>0):
        raise ValueError("time and rho must be positive")
    a,theta=2**-t,1/rho
    if not 0<a<1:
        raise ValueError("cutoff outside floating-point range")
    b=1-a
    atom=a**(theta+1)
    # Integrate in log u, resolving the endpoint that dominates the finite-age tail.
    points=[]
    for z,w in legendre(order):
        u=exp((1-z)*log(a)/2)
        weight=(-log(a)/2)*w*theta*u**(theta+1)
        points.append((1-u,weight,weight*(1/theta+log(u))))
    # Absolute uncertainty requirement for the information in (a,theta).
    # The tail score is bounded by (k+1/a)/b and 1/theta+|log a|.
    if limit is None:
        limit=1
        while True:
            z=limit+1+1/a
            tail=b**limit*(z*z/a+2*z*b/a**2+b*(1+b)/a**3)
            mult=max(1/b,1/theta+abs(log(a)))**2
            if tail*mult<1e-12: break
            limit*=2
    atom_power=1.
    powers=[1.]*len(points)
    for k in range(1,limit+1):
        terms=[pw*data[1] for pw,data in zip(powers,points)]
        pk=atom*atom_power+fsum(terms)
        dtheta=atom*atom_power*log(a)+fsum(pw*data[2] for pw,data in zip(powers,points))
        da=a**theta*(atom_power/b)*(1-k*a)
        # Chain rule for Yule's original (doubling periods, specific/generic ratio).
        dt=-LOG2*a*da
        drho=-dtheta/(rho*rho)
        if pk>0:
            yield k,pk,dt,drho
        atom_power*=b
        powers=[pw*data[0] for pw,data in zip(powers,points)]


def moment_start(hist):
    n=sum(hist.values())
    f=hist.get(1,0)/n
    mean=sum(k*c for k,c in hist.items())/n
    if not 0<f<1 or mean<=1/f:
        raise ValueError("empirical summaries have no interior moment solution")
    hi=f/(1-f)
    def at(theta):
        power=f-(1-f)*theta
        if power<=0: return float('inf'),0.
        la=log(power)/(1+theta)
        mean=1-la if theta==1 else 1-expm1((theta-1)*la)/(theta-1)
        return mean,la
    if hi>1 and mean>=hi/(hi-1):
        raise ValueError("empirical summaries are outside the finite-age range")
    lo=0.
    for _ in range(80):
        mid=(lo+hi)/2
        if mid==lo or mid==hi: break
        if at(mid)[0]<mean: lo=mid
        else: hi=mid
    theta=(lo+hi)/2
    return -at(theta)[1]/LOG2,1/theta


def summarize(t,rho,n,hist=None,order=48):
    stats=list(model(t,rho,order=order))
    I = (fsum(dx*dx/p for _,p,dx,_ in stats),
         fsum(dx*dy/p for _,p,dx,dy in stats),
         fsum(dy*dy/p for _,p,_,dy in stats))
    v0,v1,v2=invert(*I)
    f=stats[0][1]; mean=fsum(k*p for k,p,_,_ in stats)
    C=(f*(1-f), f*(1-mean),fsum(p*(k-mean)**2 for k,p,_,_ in stats))
    J1,J2=stats[0][2:]
    J3=fsum(k*dx for k,_,dx,_ in stats)
    J4=fsum(k*dy for k,_,_,dy in stats)
    det=J1*J4-J2*J3
    def moment_var(x,y): return (x*x*C[0]+2*x*y*C[1]+y*y*C[2])/(det*det)
    old=(sqrt(moment_var(J4,-J2)/n),sqrt(moment_var(-J3,J1)/n))
    new=(sqrt(v0/n),sqrt(v2/n))
    if not hist: return old,new
    prob={k:(p,dx,dy) for k,p,dx,dy in stats}
    if max(hist)>len(stats):
        prob.update({k:(p,dx,dy) for k,p,dx,dy in model(t,rho,max(hist),order)})
    sx=fsum(c*prob[k][1]/prob[k][0] for k,c in hist.items())/n
    sy=fsum(c*prob[k][2]/prob[k][0] for k,c in hist.items())/n
    return old,new,(t*exp((v0*sx+v1*sy)/t),rho*exp((v1*sx+v2*sy)/rho))


def fit(hist,order=48):
    if not hist or any(k<1 or c<0 for k,c in hist.items()) or sum(hist.values())<=0:
        raise ValueError("positive genus sizes and a nonempty frequency sample are required")
    try:
        start=moment_start(hist)
    except ValueError:
        start=(1.,1.)
    return summarize(*start,sum(hist.values()),hist,order)[2]


def read_histograms():
    result={}
    with Path(__file__).with_name('histograms.tsv').open() as source:
        for row in csv.DictReader(source,delimiter='\t'):
            result.setdefault(row['taxon'],{})[int(row['species_per_genus'])]=int(row['genera'])
    return result


if __name__=='__main__':
    for name,hist in read_histograms().items():
        n=sum(hist.values())
        old,new=summarize(*FITS[name],n)
        t,rho=moment_start(hist)
        fit=summarize(t,rho,n,hist)[2]
        print(name, n, 'historical-fit SEs',*(round(a,6) for a in old+new),
              'appendix fit',*(round(a,6) for a in (t,rho)+fit))
