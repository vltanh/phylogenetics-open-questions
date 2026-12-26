from fractions import Fraction as Q
from itertools import product

def h(x, z):
    return z / (1 + x * (1-z))

def w(p, x):
    return p*(1+x)/(1+p*x)

def a(p, x, y):
    return p*x+y+p*x*y

grid = [Q(0), Q(1,5), Q(1,2), Q(1)]
odds = grid + [Q(2), Q(10)]
count = 0
for p,x,y,z in product(grid,odds,odds,grid):
    assert 0 <= h(y,z) <= 1
    assert h(x,1-p+p*z)-h(x,1-p) == w(p,x)*h(p*x,z)
    assert h(x,h(y,z)) == h(x+y+x*y,z)
    assert h(x,1-p+p*h(y,z))-h(x,1-p) == w(p,x)*h(a(p,x,y),z)
    count += 1

# Finite-mixture recovery, including zero survival and newly born genera.
old = [(Q(2),Q(0)),(Q(3,2),Q(5)),(Q(3),Q(1,3))]
new = [(Q(1,7),Q(0)),(Q(2,5),Q(3,4))]
def pgf(m,z): return sum((v*h(x,z) for v,x in m),Q(0))
for p,y,z in product(grid,odds,grid):
    R = sum((v*w(p,x) for v,x in old),Q(0))
    M = [(v*w(p,x),a(p,x,y)) for v,x in old]+[(R*v,x) for v,x in new]
    assert pgf(M,z) == pgf(old,1-p+p*h(y,z))-pgf(old,1-p)+R*pgf(new,z)
    assert sum(v for v,x in M) == R*(1+sum(v for v,x in new))
print(f"{count} exact rational kernel cases; 96 exact mixture cases passed")
