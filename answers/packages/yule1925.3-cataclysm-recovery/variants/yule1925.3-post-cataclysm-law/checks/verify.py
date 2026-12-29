from fractions import Fraction as Q
from math import comb
from itertools import product

# Independent coefficient calculation: expand binomial survivor counts then
# the negative-binomial descendant kernel, versus pre-aggregating survivor counts.
w = {1: Q(1,4), 3: Q(1,2), 5: Q(1,4)}
for p,a in product([Q(1,5),Q(1,2),Q(1)],[Q(1),Q(2,3),Q(1,4)]):
    S = sum(v*(1-(1-p)**n) for n,v in w.items())
    for m in range(1,25):
        lhs = sum(v*comb(n,k)*p**k*(1-p)**(n-k)*comb(m-1,k-1)*a**k*(1-a)**(m-k)
                  for n,v in w.items() for k in range(1,min(n,m)+1))/S
        rhs = sum(sum(w[n]*comb(n,k)*p**k*(1-p)**(n-k) for n in w if n>=k)
                  *comb(m-1,k-1)*a**k*(1-a)**(m-k)
                  for k in range(1,min(m,max(w))+1))/S
        assert lhs == rhs
def H(x,z):
    return z/(1+x*(1-z))
for x,y,z,p in product([Q(0),Q(1,3),Q(5)],[Q(0),Q(2),Q(7)],[Q(0),Q(1,4),Q(1)],[Q(0),Q(1,3),Q(1)]):
    assert H(x,1-p+p*z)-H(x,1-p) == p*(1+x)/(1+p*x)*H(p*x,z)
    assert H(x,H(y,z)) == H(x+y+x*y,z)
print("216 rational coefficient checks and 81 kernel grid points (162 identities) passed")
