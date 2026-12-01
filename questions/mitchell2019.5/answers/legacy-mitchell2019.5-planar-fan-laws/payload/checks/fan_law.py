#!/usr/bin/env python3
"""Gaussian squared-distance laws for finite planar fans.

A gap (a,b), in radians with 0 < b-a <= 2*pi, is an open angular
component of the complement of the cone. Boundary rays belong to the cone.
The formulas are exact; scipy quadrature and floating point are numerical,
not interval-certified. No non-Gaussian finite-sample guarantee is asserted.
"""
from __future__ import annotations
import argparse, json, math
from dataclasses import dataclass
from typing import Iterable
import numpy as np
from scipy.integrate import quad
from scipy.optimize import brentq
from scipy.special import ndtr

TAU=2*math.pi
SQRT2PI=math.sqrt(2*math.pi)

def phi(x:float)->float:
    return math.exp(-x*x/2)/SQRT2PI

def qnorm(x:float)->float:
    return float(ndtr(-x))

def unit(a:float)->tuple[float,float]:
    return math.cos(a), math.sin(a)

def dot(x,y):
    return x[0]*y[0]+x[1]*y[1]

@dataclass(frozen=True)
class Fan:
    gaps:tuple[tuple[float,float],...]

    def __post_init__(self):
        # Normalization and disjointness are checked modulo the full turn.
        seg=[]
        for a,b in self.gaps:
            if not math.isfinite(a+b) or not (0 < b-a <= TAU+1e-12):
                raise ValueError('each gap must have length in (0,2*pi]')
            w=min(b-a,TAU); aa=a%TAU; bb=aa+w
            if bb <= TAU+1e-12:
                seg.append((aa,min(bb,TAU)))
            else:
                seg.extend([(aa,TAU),(0,bb-TAU)])
        seg.sort()
        if any(y>x+1e-11 for (_,y),(x,_) in zip(seg,seg[1:])):
            raise ValueError('complementary gaps must not overlap')
        if sum(b-a for a,b in self.gaps)>TAU+1e-10:
            raise ValueError('total gap length exceeds 2*pi')

    @classmethod
    def rays(cls,angles:Iterable[float])->'Fan':
        raw=[float(x) for x in angles]
        if any(not math.isfinite(x) for x in raw):
            raise ValueError('ray angles must be finite')
        a=sorted(set(x%TAU for x in raw))
        if not a:
            raise ValueError('use at least one ray')
        return cls(tuple((x, a[(i+1)%len(a)]+(TAU if i==len(a)-1 else 0))
                         for i,x in enumerate(a)))

    def widths(self):
        return [min(b-a,TAU) for a,b in self.gaps]

    def excess(self):
        return sum(max(0,w-math.pi) for w in self.widths())

    def central_signature(self):
        """The complete central-law invariant; angular ordering is immaterial."""
        return sorted(self.widths())

    def squared_distance(self,point):
        x,y=point; r2=x*x+y*y
        if r2==0:
            return 0.0
        theta=math.atan2(y,x)%TAU
        for a,b in self.gaps:
            h=(theta-a)%TAU; w=b-a
            if 0 < h < w:
                delta=min(h,w-h,math.pi/2)
                return r2*math.sin(delta)**2
        return 0.0

    def density(self,t:float,mean=(0.0,0.0))->float:
        if not math.isfinite(t) or not t>0:
            raise ValueError('continuous density requires a finite t>0')
        s=math.sqrt(t); mu=self._mean(mean); m2=dot(mu,mu)
        val=0.0
        for left,right in self.gaps:
            w=right-left
            c=0.0 if w>=math.pi else 1/math.tan(w/2)
            ul=unit(left); vl=(-ul[1],ul[0])
            ur=unit(right); vr=(ur[1],-ur[0])
            for u,v in [(ul,vl),(ur,vr)]:
                A=dot(mu,u); B=dot(mu,v)
                val+=phi(s-B)*qnorm(c*s-A)/(2*s)
            if w>math.pi:
                # exp combined inside integrand to avoid an overflow/underflow product.
                integrand=lambda theta: math.exp(-(t+m2)/2+s*dot(mu,unit(theta)))/(4*math.pi)
                val+=quad(integrand,left+math.pi/2,right-math.pi/2,
                          epsabs=2e-12,epsrel=2e-12)[0]
        return val

    def central_density(self,t:float)->float:
        if not math.isfinite(t) or not t>0:
            raise ValueError('t must be finite and positive')
        s=math.sqrt(t)
        k=sum(qnorm(s*(0 if w>=math.pi else 1/math.tan(w/2)))
              for w in self.widths())
        return math.exp(-t/2)/math.sqrt(2*math.pi*t)*k+self.excess()*math.exp(-t/2)/(4*math.pi)

    @staticmethod
    def _radial_tail(r0,theta,mean):
        if not math.isfinite(r0) or r0>max(40,math.hypot(*mean)+40):
            return 0.0
        m=dot(mean,unit(theta)); z=r0-m; m2=dot(mean,mean)
        # This is the analytic radial Gaussian integral, not a Gaussian-tail approximation.
        bracket=math.exp(-z*z/2)+m*SQRT2PI*qnorm(z)
        return max(0.0,math.exp(-(m2-m*m)/2)*bracket/TAU)

    @staticmethod
    def _mean(mean):
        mu=tuple(map(float,mean))
        if len(mu)!=2 or any(not math.isfinite(x) for x in mu):
            raise ValueError('mean must consist of two finite numbers')
        return mu

    def survival(self,t:float,mean=(0.0,0.0))->tuple[float,float]:
        """P(D>t), with scipy's (non-certified) accumulated quadrature error estimate."""
        mu=self._mean(mean)
        if not math.isfinite(t):
            raise ValueError('statistic must be finite')
        if t<0:
            return 1.0,0.0
        s=math.sqrt(t); total=err=0.0
        for left,right in self.gaps:
            width=right-left
            cuts=sorted(set([left,right,(left+right)/2]+
                            ([left+math.pi/2,right-math.pi/2] if width>math.pi else [])))
            def integrand(theta):
                delta=min(theta-left,right-theta,math.pi/2)
                q=math.sin(max(0,delta))
                if q<=0 and t>0:
                    return 0.0
                return self._radial_tail(0.0 if t==0 else s/q,theta,mu)
            for a,b in zip(cuts,cuts[1:]):
                v,e=quad(integrand,a,b,epsabs=2e-11,epsrel=2e-11,limit=160)
                total+=v; err+=e
        return min(1.0,max(0.0,total)),err

    def atom(self,mean=(0.0,0.0))->float:
        mean=self._mean(mean)
        if mean==(0.0,0.0):
            return max(0.0,1-sum(self.widths())/TAU)
        return max(0.0,1-self.survival(0,mean)[0])

    def upper_critical(self,alpha:float,mean=(0.0,0.0))->float:
        """Nonrandomized reject-if-D>c cutoff. At an atom this can be conservative."""
        self._mean(mean)
        if not math.isfinite(alpha) or not 0<alpha<1:
            raise ValueError('alpha must lie in (0,1)')
        if self.survival(0,mean)[0]<=alpha:
            return 0.0
        hi=1.0
        while self.survival(hi,mean)[0]>alpha:
            hi*=2
        return brentq(lambda t:self.survival(t,mean)[0]-alpha,0,hi,xtol=1e-11)

    def whiten(self,covariance,mean):
        """Whiten an SPD covariance, transforming all boundaries with orientation preserved."""
        S=np.asarray(covariance,dtype=float)
        if S.shape!=(2,2) or not np.all(np.isfinite(S)) or not np.array_equal(S,S.T):
            raise ValueError('covariance must be a finite symmetric 2x2 matrix')
        mean=self._mean(mean)
        L=np.linalg.cholesky(S)
        W=np.linalg.inv(L)
        def angle(theta):
            v=W@np.asarray(unit(theta))
            return math.atan2(float(v[1]),float(v[0]))%TAU
        gaps=[]
        for a,b in self.gaps:
            aa=angle(a)
            w=TAU if abs(b-a-TAU)<1e-12 else (angle(b)-aa)%TAU
            gaps.append((aa,aa+w))
        return Fan(tuple(gaps)),tuple(W@np.asarray(mean,dtype=float))

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--rays-deg',nargs='+',type=float)
    ap.add_argument('--gaps-deg',help='JSON array of complementary angular intervals')
    ap.add_argument('--mean',nargs=2,type=float,default=[0,0])
    ap.add_argument('--covariance',help='JSON 2x2 positive-definite covariance')
    ap.add_argument('--statistic',type=float,default=1.0)
    ap.add_argument('--alpha',type=float,default=.05)
    args=ap.parse_args()
    if not math.isfinite(args.statistic) or args.statistic<0:
        ap.error('statistic must be finite and nonnegative')
    if bool(args.rays_deg)==bool(args.gaps_deg):
        ap.error('supply exactly one of --rays-deg and --gaps-deg')
    if args.rays_deg:
        fan=Fan.rays(math.radians(x) for x in args.rays_deg)
    else:
        fan=Fan(tuple(tuple(math.radians(x) for x in pair) for pair in json.loads(args.gaps_deg)))
    mean=tuple(args.mean)
    if args.covariance:
        fan,mean=fan.whiten(json.loads(args.covariance),mean)
    tail,err=fan.survival(args.statistic,mean)
    print(json.dumps({'status':'Partial','model':'exact Gaussian distance law',
          'mean_after_whitening':mean,'gaps_degrees':[[math.degrees(a),math.degrees(b)] for a,b in fan.gaps],
          'statistic':args.statistic,'upper_tail':tail,'quadrature_error_estimate':err,
          'density':fan.density(args.statistic,mean) if args.statistic>0 else None,
          'atom_at_zero':fan.atom(mean),'alpha':args.alpha,
          'critical_value':fan.upper_critical(args.alpha,mean),
          'numerics':'floating-point evaluation; not interval-certified; Gaussian model only'},indent=2))

if __name__=='__main__':
    main()
