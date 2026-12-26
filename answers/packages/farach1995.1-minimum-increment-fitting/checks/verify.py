from fractions import Fraction as F
from itertools import product

def sym(d,t,r): return all(abs(x-y)<=r for x,y in zip(d,t))
def inc(d,t,b): return all(x<=y<=x+b for x,y in zip(d,t))
def shift(d,c): return tuple(x+c for x in d)
def four(t):
    sums=[t[0]+t[1],t[2]+t[3],t[4]+t[5]]
    return all(sums[i]<=max(sums[(i+1)%3],sums[(i+2)%3]) for i in range(3))
grid=[F(i,2) for i in range(-4,9)]
for d,t,b in product(grid, repeat=3):
    assert inc((d,),(t,),b)==sym((d+b/2,),(t,),b/2)
    assert inc((d-b,),(t,),2*b)==sym((d,),(t,),b)
for d,t,c,r in product(grid,repeat=4):
    if sym((d+c,),(t,),r):
        assert inc((d,),(t+max(0,r-c),),max(c+r,2*r))
d=(2,2,2,2,3,3)
for k in (F(1,2),F(1)):
    t=(2+k,2+k,2,2,2+k,2+k)
    assert four(t)
    if k==F(1,2): assert sym(d,t,k)
    else: assert inc(d,t,k)
for t in product([F(i,4) for i in range(6,15)],repeat=6):
    if four(t):
        assert max(abs(a-b) for a,b in zip(d,t))>=F(1,2)
        if all(a<=b for a,b in zip(d,t)):
            assert max(b-a for a,b in zip(d,t))>=1
print("Exact rational smoke checks passed; not a substitute for Lean or the proof.")
