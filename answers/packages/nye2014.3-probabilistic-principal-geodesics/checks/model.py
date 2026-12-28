"""Exact structural and numerical inference for probabilistic principal lines on metric spiders.

The reference MLE solves an explicitly strictly convex one-dimensional potential;
no stochastic optimizer, unknown-normalizer approximation, or pseudolikelihood is used.
"""
from __future__ import annotations
import math
import random
from dataclasses import dataclass
from itertools import combinations
from fractions import Fraction

@dataclass(frozen=True)
class Rates:
    lam: float
    gam: float
    def __post_init__(self):
        if not (0 < self.gam < self.lam):
            raise ValueError('Require lambda > gamma > 0 (identifiable principal/noise rates)')


def constants(k: int, rates: Rates):
    if k < 3: raise ValueError('Need at least three rays for a branching metric spider')
    axis = math.sqrt(math.pi / rates.gam)
    half = math.sqrt(math.pi) / (2*math.sqrt(rates.lam))
    return axis, (k-2)*half, k*half


def w(k: int, rates: Rates, a: float):
    A,B,_=constants(k,rates)
    return A/(A+B*math.exp(-rates.gam*a*a))


def K(k: int, rates: Rates, a: float):
    A,B,_=constants(k,rates)
    return rates.gam*a*a+math.log(A+B*math.exp(-rates.gam*a*a))


def log_normalizer(k: int, rates: Rates, a: float):
    A,B,_=constants(k,rates)
    return math.log(A+B*math.exp(-rates.gam*a*a))


def derivative_K(k: int, rates: Rates, a: float):
    return 2*rates.gam*a*w(k,rates,a)


def curvature_K(k: int, rates: Rates, a: float):
    v=w(k,rates,a)
    return 2*rates.gam*v+4*rates.gam**2*a*a*v*(1-v)


def expected_z(k:int, rates:Rates, a:float):
    return a*w(k,rates,a)


def variance_z(k:int, rates:Rates, a:float):
    v=w(k,rates,a)
    return v/(2*rates.gam)+a*a*v*(1-v)


def fisher_information(k:int, rates:Rates, a:float):
    return 4*rates.gam**2*variance_z(k,rates,a)


def validate_obs(data, k):
    if not data: raise ValueError('nonempty sample required')
    if any(not (isinstance(j,int) and 0<=j<k and math.isfinite(float(r)) and float(r)>0) for j,r in data):
        raise ValueError('valid ray indices and strictly positive finite radii required')


def moments(data,k):
    validate_obs(data,k)
    first=[0.]*k; second=[0.]*k
    for j,r in data:
        first[j]+=float(r); second[j]+=float(r)**2
    return first,second


def pair_coordinate(j,k,ray,r):
    return r if ray==j else (-r if ray==k else 0)


def energy(rates: Rates, j:int,k:int,ray:int,r:float,a:float):
    proj=pair_coordinate(j,k,ray,r)
    residual=0 if ray in (j,k) else r*r
    return rates.lam*residual+rates.gam*(proj-a)**2


def exact_energy(rates, j,k,ray,r,a):
    proj=pair_coordinate(j,k,ray,r)
    residual=0 if ray in (j,k) else r*r
    return rates[0]*residual+rates[1]*(proj-a)**2


def logdensity(k:int,rates:Rates,j:int,h:int,a:float,ray:int,r:float):
    return -energy(rates,j,h,ray,r,a)-log_normalizer(k,rates,a)


def direct_loglike(data,k,rates,j,h,a):
    validate_obs(data,k)
    return sum(logdensity(k,rates,j,h,a,ray,float(r)) for ray,r in data)


def reduced_loglike(data,k,rates,j,h,a,precomp=None):
    first,second = moments(data,k) if precomp is None else precomp
    n=len(data)
    return (-rates.lam*sum(second) +
            (rates.lam-rates.gam)*(second[j]+second[h]) +
            2*rates.gam*a*(first[j]-first[h])-n*K(k,rates,a))


def location_root(k:int,rates:Rates, signed_coordinate_mean:float, tol:float=2e-13):
    """Inverts a*w(a). K''>0 makes the solution unique for every real mean."""
    if signed_coordinate_mean==0: return 0.
    sign=1 if signed_coordinate_mean>0 else -1
    target=abs(signed_coordinate_mean)
    lo,hi=0.,max(1.,2*target)
    while expected_z(k,rates,hi)<target: hi*=2
    for _ in range(90):
        mid=(lo+hi)/2
        if expected_z(k,rates,mid)<target: lo=mid
        else: hi=mid
        if hi-lo<tol: break
    return sign*(lo+hi)/2


def fit_line(data,k,rates):
    first,second=moments(data,k)
    n=len(data)
    vals=[]
    for j,h in combinations(range(k),2):
        a=location_root(k,rates,(first[j]-first[h])/n)
        score=reduced_loglike(data,k,rates,j,h,a,(first,second))
        vals.append((score,j,h,a))
    best=max(t[0] for t in vals)
    top=[v for v in vals if v[0]>=best-1e-10]
    return {'value':best,'pairs':tuple((j,h,a) for _,j,h,a in top),'all':vals}


def baseline_loglike(data,k,rates):
    _,second=moments(data,k)
    return -rates.lam*sum(second)-len(data)*math.log(constants(k,rates)[2])


def flat_gains(samples,rays,rates):
    """Independent product-spider factor model; select top likelihood improvements."""
    if len(samples)!=len(rays): raise ValueError('one sample list per factor')
    out=[]
    for data,k in zip(samples,rays):
        fit=fit_line(data,k,rates)
        out.append(fit['value']-baseline_loglike(data,k,rates))
    return out


def fit_rank(samples,rays,rates,s,allow_null=False):
    if not (0<=s<=len(samples)):raise ValueError('invalid rank')
    gains=flat_gains(samples,rays,rates)
    order=sorted(range(len(samples)), key=lambda i:(-gains[i],i))
    chosen=tuple(i for i in order[:s] if (gains[i]>0 or not allow_null))
    return {'selected':chosen, 'gain':sum(gains[i] for i in chosen),'all_gains':gains}


def sample_line(n,k,rates,j,h,a,seed=0):
    rng=random.Random(seed)
    included=w(k,rates,a)
    others=[x for x in range(k) if x not in (j,h)]
    data=[]
    for _ in range(n):
        if rng.random()<included:
            z=rng.gauss(a,math.sqrt(1/(2*rates.gam)))
            data.append((j if z>=0 else h,abs(z)))
        else:
            ray=rng.choice(others)
            r=abs(rng.gauss(0.,math.sqrt(1/(2*rates.lam))))
            data.append((ray,r))
    return data


def moment_gap_at_origin(data,k,rates):
    """At fixed a=0, the likelihood is maximized by the two largest second moments."""
    _,second=moments(data,k)
    order=sorted(range(k),key=lambda i:(-second[i],i))
    return tuple(sorted(order[:2]))
