"""Exact rational checks of thinning, composition and recovery on finite mixtures."""
from fractions import Fraction as Q
from itertools import product

def g(x,z): return x*z/(1-(1-x)*z)
def den(p,x): return p+(1-p)*x
def s(p,x): return p/den(p,x)
def f(p,x): return x/den(p,x)
pos=[Q(i,8) for i in range(1,9)]
unit=[Q(i,8) for i in range(9)]
n=0
for p,x,a,z in product(pos,pos,pos,unit):
    assert g(x,1-p+p*z)-g(x,1-p)==s(p,x)*g(f(p,x),z)
    assert g(x,g(a,z))==g(x*a,z)
    assert g(x,1-p+p*g(a,z))-g(x,1-p)==s(p,x)*g(f(p,x)*a,z)
    assert p<=s(p,x)<=1 and 0<f(p,x)<=1
    n+=1
# Check mixture normalization and exact old-genus recovery formula.
weights=[Q(1,6),Q(1,3),Q(1,2)]
xs=[Q(1,8),Q(1,2),Q(1)]
for p,a,z in product(pos,pos,unit):
    S=sum(w*s(p,x) for w,x in zip(weights,xs))
    lhs=sum(w*(g(x,1-p+p*g(a,z))-g(x,1-p)) for w,x in zip(weights,xs))/S
    rhs=sum(w*s(p,x)*g(f(p,x)*a,z) for w,x in zip(weights,xs))/S
    assert lhs==rhs
    assert sum(w*s(p,x)/S for w,x in zip(weights,xs))==1
print(f"{n} exact rational kernel cases and {len(pos)**2*len(unit)} mixture cases passed")
