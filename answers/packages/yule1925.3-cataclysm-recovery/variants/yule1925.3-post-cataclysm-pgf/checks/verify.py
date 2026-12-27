"""Exact rational regressions, no third-party dependencies."""
from fractions import Fraction as Q
from itertools import product

def G(u, z):
    return u*z/(1-(1-u)*z)

def kernel(u,p,v,z):
    D=p+(1-p)*u
    return G(u,1-p+p*G(v,z))-G(u,1-p), p/D*G(u*v/D,z)

def run():
    grid = [Q(1,10),Q(1,3),Q(1,2),Q(2,3),Q(9,10),Q(1)]
    zs=[Q(0),*grid]
    count=0
    for u,p,v,z in product(grid,grid,grid,zs):
        l,r=kernel(u,p,v,z)
        assert l == r
        count+=1
    print("geometric rational cases:",count)
    for p,c,v,z in product(grid,grid,grid,zs):
        F=lambda x: (x+3*x**3)/4
        # A generic valid B = c*G_v + (1-c)*z, to test the count algebra.
        B=lambda x:c*G(v,x)+(1-c)*x
        q=1-p
        Z=1-F(q)
        old=F(q+p*G(v,z))-F(q)
        countpgf=old+Z/c*(B(z)-c*G(v,z))
        recovery=B(z)+c*(old/Z-G(v,z))
        assert recovery==countpgf/(Z/c)
        assert 0<=recovery<=1
        if z in (0,1):
            assert recovery==z
    print("count and normalization cases:",len(grid)**3*len(zs))
    for c,x,y,j in product(zs,zs,zs,zs):
        assert abs(c*x+j-(c*y+j))==c*abs(x-y)<=c
    print("event stability cases:",len(zs)**4)

if __name__=="__main__":
    run()
