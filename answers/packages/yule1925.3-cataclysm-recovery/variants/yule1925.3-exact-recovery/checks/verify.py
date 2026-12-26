"""Exact rational regression tests of the paper's kernel identities."""
from fractions import Fraction as Q
from itertools import product
def G(k,z): return z/(1+k*(1-z))
def W(k,p): return p*(1+k)/(1+k*p)
def K(k,l): return k+l+k*l
odds=[Q(0),Q(1,3),Q(1),Q(5),Q(29,2)]
unit=[Q(0),Q(1,9),Q(1,2),Q(8,9),Q(1)]
n=0
for k,l,p,z in product(odds,odds,unit,unit):
    assert G(k,1-p+p*z)-G(k,1-p)==W(k,p)*G(k*p,z)
    assert G(k,G(l,z))==G(K(k,l),z)
    assert 1-G(k,1-p)==W(k,p)
    assert G(k,1-p+p*G(l,z))-G(k,1-p)==W(k,p)*G(K(k*p,l),z)
    n+=1
# Exact mixture (two arbitrary cohorts); avoids p=0 (extinction of all genera).
for p,l,z,c in product(unit[1:],odds,unit,unit):
    E=lambda f: Q(2,5)*f(Q(1,3))+Q(3,5)*f(Q(5))
    F=lambda z:E(lambda k:G(k,z))
    J=(1-c)*G(Q(1,2),z)
    a=c*(F(1-p+p*G(l,z))-F(1-p))/(1-F(1-p))+J
    b=c*E(lambda k:W(k,p)*G(K(k*p,l),z))/E(lambda k:W(k,p))+J
    assert a==b
    n+=1
for c,u,v,w in product(unit,unit,unit,unit):
    assert abs((c*u+(1-c)*v)-(c*w+(1-c)*v))<=c
    n+=1
print(f"{n} exact rational regression cases passed")
