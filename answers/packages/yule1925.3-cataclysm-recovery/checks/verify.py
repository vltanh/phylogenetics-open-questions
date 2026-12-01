"""Independent exact arithmetic regression; standard library only."""
from fractions import Fraction as F
from math import comb
from itertools import product

def geom(x,z): return z/(1+x*(1-z))
def weight(p,x): return p*(1+x)/(1+p*x)
def recover(p,x,y): return p*x+y+p*x*y

X=[F(0),F(1,4),F(1),F(3)]
P=[F(0),F(1,5),F(2,3),F(1)]
Y=[F(0),F(1,3),F(2)]
Z=[F(0),F(1,7),F(1,2),F(1)]
n1=n2=0
for x,p,y,z in product(X,P,Y,Z):
    assert geom(x,1-p+p*geom(y,z))-geom(x,1-p)==weight(p,x)*geom(recover(p,x,y),z)
    n1+=1
for x,p,y,k in product(X,P,Y,range(1,7)):
    N=36
    a=F(1)/(1+x); b=F(1)/(1+y)
    lower=F(0)
    for n in range(1,N+1):
        base=a*(1-a)**(n-1)
        for j in range(1,min(n,k)+1):
            lower+=base*comb(n,j)*p**j*(1-p)**(n-j)*comb(k-1,j-1)*b**j*(1-b)**(k-j)
    r=recover(p,x,y); c=F(1)/(1+r)
    exact=weight(p,x)*c*(1-c)**(k-1)
    assert 0<=exact-lower<=(1-a)**N
    n2+=1
print(f"{n1} exact PGF identities; {n2} independently bounded coefficient checks")
