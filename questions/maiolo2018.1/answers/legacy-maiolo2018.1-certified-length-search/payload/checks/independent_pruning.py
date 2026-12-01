from fractions import Fraction as F
from collections import defaultdict
from math import factorial
import mpmath as mp

def alignments(x,y,i=0,j=0):
    if i==len(x) and j==len(y):
        yield ()
    if i<len(x):
        for tail in alignments(x,y,i+1,j): yield ((x[i],None),)+tail
    if j<len(y):
        for tail in alignments(x,y,i,j+1): yield ((None,y[j]),)+tail
    if i<len(x) and j<len(y):
        for tail in alignments(x,y,i+1,j+1): yield ((x[i],y[j]),)+tail

def enumerate_profile(x,y,a,b,g):
    profile={}; counts=defaultdict(int)
    for path in alignments(x,y):
        value=F(1,factorial(len(path)))
        for u,v in path: value*=g if u is None or v is None else a if u==v else b
        profile[len(path)]=max(profile.get(len(path),F(0)),value)
        counts[len(path)]+=1
    return profile,counts

# Direct enumeration of every literal gap/interleaving path, not just matchings.
for R in (21,40,100,10000):
    b=F(1,(R+3)**2); a=R*b; g=F(1,R+3)
    got,counts=enumerate_profile('CAA','TTC',a,b,g)
    want={3:F(1,6),4:F(1,24),5:F(R,120),6:F(1,720)}
    assert {k:v/b**3 for k,v in got.items()}==want
    assert got[4]<got[3]<got[5] and got[6]<got[5]
    print('R',R,'counts',dict(counts),'optimal/first',got[5]/got[3])

# Arbitrarily long runs of decreasing length layers.
for n in range(2,7):
    R=2*factorial(2*n-1)//factorial(n)+1
    b=F(1,(R+3)**2); a=R*b; g=F(1,R+3)
    got,counts=enumerate_profile('C'+'A'*(n-1),'T'*(n-1)+'C',a,b,g)
    want={k:F(1,factorial(k)) for k in range(n,2*n+1)}
    want[2*n-1]=F(R,factorial(2*n-1))
    assert {k:v/b**n for k,v in got.items()}==want
    print('n',n,'paths',sum(counts.values()),'max length',max(got,key=got.get))

# Independent raw two-tip PIP pruning, with both branches strictly positive.
# Root events plus integrated branch insertions; gap is absorbing.
mp.mp.dps=80
rho=mp.mpf(8)/43
mu=mp.mpf(1)
lam=rho*mu
t=mp.log(2)/2
s=-mp.log(mp.mpf(39)/43)/(2*t)
d=mp.exp(-t)
z=mp.exp(-s*t)
def trans(a,b):
    if b==4: return 1-d
    return d*((1+3*z)/4 if a==b else (1-z)/4)
raw={}
for a in range(5):
 for b in range(5):
    if a==b==4: continue
    v=rho*sum(trans(c,a)*trans(c,b)/4 for c in range(4))
    if a<4 and b==4: v+=rho*(1-d)/4
    if a==4 and b<4: v+=rho*(1-d)/4
    expected=mp.mpf(1)/43 if 4 in (a,b) else mp.mpf(40 if a==b else 1)/43**2
    assert abs(v-expected)<mp.mpf('1e-78')
    raw[a,b]=v
assert abs(sum(raw.values())-rho*(2-mp.mpf(1)/2))<mp.mpf('1e-78')
print('24 raw PIP column intensities agree to 78 decimal places; visible rate',mp.nstr(sum(raw.values()),25))
