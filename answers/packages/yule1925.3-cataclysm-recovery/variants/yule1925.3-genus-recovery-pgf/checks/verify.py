from fractions import Fraction as Q
from itertools import product

def geom(r, z):
    return z / (1 + r * (1 - z))

def weight(r, p):
    return p * (1 + r) / (1 + p * r)

vals = [Q(0), Q(1,4), Q(1), Q(3), Q(12)]
probs = [Q(1,20), Q(1,2), Q(1)]
zs = [Q(0), Q(1,4), Q(2,3), Q(1)]
n = 0
for r,u,p,z in product(vals, vals, probs, zs):
    assert geom(r,1-p+p*geom(u,z))-geom(r,1-p) == weight(r,p)*geom(p*r+u+p*r*u,z)
    assert 1-geom(r,1-p) == weight(r,p)
    n += 1
print(n, "exact rational recovery and survival checks passed")
