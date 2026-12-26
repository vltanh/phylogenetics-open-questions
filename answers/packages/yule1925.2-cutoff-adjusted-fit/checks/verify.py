"""Independent exact-rational checks of the algebraic identities and TV bound."""
from fractions import Fraction as F
from itertools import product
def g(x,z): return z/(1+x*(1-z))
def d(q,t): return 1-(1-q)*t
def w(q,r,t): return (q/d(q,t))**r
grid=[F(i,8) for i in range(9)]
pos=grid[1:]
count=0
for x,q,z in product([F(0),F(1,3),F(1),F(4),F(12)],pos,grid):
    assert g(x,1-q+q*z)-g(x,1-q)==q*(1+x)/(1+q*x)*g(q*x,z)
    count+=1
for q,r,t in product(pos,range(1,6),pos):
    D=d(q,t); u=q*t/D
    assert u/(u+q*(1-u))==t
    assert r*u**(r-1)*(q/D**2)*D==r*t**(r-1)*w(q,r,t)
    assert u**r*D==t**r*D*w(q,r,t)
    count+=3
for q,r,b,t in product(pos,range(1,6),grid,grid):
    if b<=t:
        assert 0<d(q,b)*w(q,r,b)<=w(q,r,t)<=1
        count+=1
for r,p,u,v in product(pos,grid,grid,grid):
    m=r*r
    A=p*(m+(1-m)*u)
    B=(1-p)*(m+(1-m)*v)
    assert abs(A/(A+B)-p)<=(1-r)/(1+r)
    count+=1
for r in pos:
    p=r/(1+r)
    A=p; B=r*r*(1-p)
    assert A/(A+B)-p==(1-r)/(1+r)
    count+=1
print(f"{count} exact rational assertions passed")
