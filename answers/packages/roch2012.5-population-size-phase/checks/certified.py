#!/usr/bin/env python3
"""Exact rational enclosures for the variable-population STEAC Chernoff coefficient.
No floating point is used. The proof of each exp enclosure is the positive Taylor
series with a geometric tail bound, followed by directed dyadic rounding.
"""
from fractions import Fraction as F
import argparse, json

class Interval:
    bits = 256
    def __init__(self, lo, hi=None):
        lo, hi = F(lo), F(lo if hi is None else hi)
        if lo > hi: raise ValueError('reversed interval')
        n = 1 << self.bits
        self.lo = F((lo.numerator*n)//lo.denominator, n)
        self.hi = F(-((-hi.numerator*n)//hi.denominator), n)
    @staticmethod
    def cast(v): return v if isinstance(v, Interval) else Interval(v)
    def __add__(self,v):
        v=self.cast(v); return Interval(self.lo+v.lo,self.hi+v.hi)
    __radd__=__add__
    def __neg__(self): return Interval(-self.hi,-self.lo)
    def __sub__(self,v): return self+-self.cast(v)
    def __rsub__(self,v): return self.cast(v)+-self
    def __mul__(self,v):
        v=self.cast(v); a=[self.lo*v.lo,self.lo*v.hi,self.hi*v.lo,self.hi*v.hi]
        return Interval(min(a),max(a))
    __rmul__=__mul__
    def reciprocal(self):
        if self.lo<=0<=self.hi: raise ZeroDivisionError('interval includes zero')
        return Interval(1/self.hi,1/self.lo)
    def __truediv__(self,v): return self*self.cast(v).reciprocal()
    def __rtruediv__(self,v): return self.cast(v)*self.reciprocal()
    def __pow__(self,k):
        if k<0:return self.reciprocal()**(-k)
        r=Interval(1)
        for _ in range(k):r=r*self
        return r
    def json(self):return [str(self.lo),str(self.hi)]

def exp_interval(r):
    r=F(r)
    if r==0:return Interval(1)
    neg=r<0;r=abs(r);k=0
    while r>F(1,2):r/=2;k+=1
    s=F(1);term=F(1);m=0
    target=F(1,1<<(Interval.bits+12+k))
    while True:
        nxt=term*r/(m+1)
        tail=nxt/(1-r/(m+2))
        if tail<=target:break
        term=nxt;s+=term;m+=1
    v=Interval(s,s+tail)
    if neg:v=v.reciprocal()
    for _ in range(k):v=v*v
    return v

def values(theta,x,z):
    theta,x,z=map(F,(theta,x,z))
    if theta<=0 or x<=0 or not (0<=z<1):raise ValueError('theta,x positive; 0<=z<1')
    q=exp_interval(-theta*x)
    B=(1+1/(1+z)+1/(1-z))/3
    Bd=(-1/(1+z)**2+1/(1-z)**2)/3
    if z==theta:
        early=theta*x/(1+theta)*q
        early_d=-theta*(x/(1+theta)**2+x*x/(2*(1+theta)))*q
    else:
        v=exp_interval(-z*x)
        A=theta/((1+z)*(theta-z))
        Ad=A*(1/(theta-z)-1/(1+z))
        early=A*(v-q)
        early_d=Ad*(v-q)-x*A*v
    return early+B*q,early_d+Bd*q

def certificate(theta,x,steps=48,bits=256):
    theta,x=F(theta),F(x)
    Interval.bits=bits
    lo,hi=F(0),F(1,2)
    fl,dl=values(theta,x,lo)
    if dl.hi>=0:raise ArithmeticError('increase precision: derivative at zero not certified negative')
    while True:
        fh,dh=values(theta,x,hi)
        if dh.lo>0:break
        if dh.hi>=0:raise ArithmeticError('increase precision: uncertain derivative sign')
        hi=(1+hi)/2
        if 1-hi<F(1,1<<bits//4):raise ArithmeticError('increase precision for boundary minimizer')
    for _ in range(steps):
        mid=(lo+hi)/2;fm,dm=values(theta,x,mid)
        if dm.hi<0:lo,fl,dl=mid,fm,dm
        elif dm.lo>0:hi,fh,dh=mid,fm,dm
        else:break
    width=hi-lo
    lower=max(fl.lo+dl.lo*width,fh.lo-dh.hi*width,F(0))
    upper=min(fl.hi,fh.hi)
    return {'theta':str(theta),'x':str(x),'bits':bits,
        'tilt_interval':[str(lo),str(hi)],
        'left_value':fl.json(),'left_derivative':dl.json(),
        'right_value':fh.json(),'right_derivative':dh.json(),
        'coefficient_interval':[str(lower),str(upper)],
        'meaning':'Unique minimizer is between tilts; supporting-line enclosure for minimum MGF.'}

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('theta');p.add_argument('x');p.add_argument('--steps',type=int,default=48)
    p.add_argument('--bits',type=int,default=256)
    a=p.parse_args();print(json.dumps(certificate(a.theta,a.x,a.steps,a.bits),indent=2))
if __name__=='__main__':main()
