#!/usr/bin/env python3
"""Independent rational hidden-state and inverse checks; not a Lean kernel run."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
from random import Random
import json
import math
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from recover import walsh, recover, spectrum

counts = {"hidden_assignments":0, "distribution_checks":0, "exact_inverse_coordinates":0,
          "walsh_coordinates":0, "k3p_checks":0, "instances":0}

def char(x,s):
    return 1 if (x&s).bit_count()%2 == 0 else -1

def direct_transform(p):
    return [sum((char(x,s)*p[s] for s in range(len(p))), F(0)) for x in range(len(p))]

def enumerate_hidden(d, channels):
    p=[F(0)]*(1<<d)
    for bits in product((0,1),repeat=len(channels)):
        target=0; prob=F(1)
        for bit,(mask,eta) in zip(bits,channels):
            r=(1-eta)/2
            prob*=r if bit else 1-r
            if bit: target^=mask
        p[target]+=prob
        counts['hidden_assignments']+=1
    return p

def check(d,channels):
    n=1<<d
    p=enumerate_hidden(d,channels)
    assert all(x>=0 for x in p) and sum(p)==1
    q=direct_transform(p)
    expected=[math.prod((eta for s,eta in channels if char(x,s)==-1),start=F(1)) for x in range(n)]
    assert q==expected==walsh(p)
    assert walsh(q)==[n*x for x in p]
    counts['walsh_coordinates']+=3*n
    assert q[0]==1 and all(x>0 for x in q)
    aggregated=[F(1)]*n
    for s,eta in channels:
        if s: aggregated[s]*=eta
    for s in range(1,n):
        plus=math.prod((q[x] for x in range(n) if char(x,s)==1),start=F(1))
        minus=math.prod((q[x] for x in range(n) if char(x,s)==-1),start=F(1))
        assert aggregated[s]**(n//2)==minus/plus
        counts['exact_inverse_coordinates']+=1
    logs=recover([float(x) for x in q])
    assert max((abs(x-math.log(y)) for x,y in zip(logs,aggregated)),default=0)<1e-10
    assert max((abs(a-float(b)) for a,b in zip(spectrum(logs),q)),default=0)<1e-10
    counts['distribution_checks']+=n
    counts['instances']+=1

check(0,[])
check(0,[(0,F(1,3))])
for d in range(1,4):
    for exponents in product((0,1,2),repeat=(1<<d)-1):
        channels=[(i+1,F(1,2)**e) for i,e in enumerate(exponents) if e]
        check(d,channels)
rng=Random(20261129)
for d in range(1,7):
    for k in range(18):
        channels=[(rng.randrange(1<<d),rng.choice([F(1),F(1,2),F(2,3),F(3,4)])) for _ in range(min(k,7))]
        check(d,channels)

# Actual four-state edge increments, independent of the inverse formulas.
for e1,e2,e3 in product([F(1),F(1,2),F(2,3),F(3,4)],repeat=3):
    p=enumerate_hidden(2,[(1,e1),(2,e2),(3,e3)])
    a,b,c=e2*e3,e1*e3,e1*e2
    expected=[(1+a+b+c)/4,(1+a-b-c)/4,(1-a+b-c)/4,(1-a-b+c)/4]
    assert p==expected
    assert [p[0]+p[1]-p[2]-p[3],p[0]-p[1]+p[2]-p[3],p[0]-p[1]-p[2]+p[3]]==[a,b,c]
    assert b*c/a==e1**2 and a*c/b==e2**2 and a*b/c==e3**2
    counts['k3p_checks']+=8

# Three-taxon K3P masks on the two nonreference leaves; three increments/edge.
# Splits {1}, {2}, {1,2} are pairwise distinct, as are their 9 colored masks.
for j in range(16):
    channels=[]
    for split in (1,2,3):
        for increment in (1,2,3):
            mask=sum(increment<<(2*leaf) for leaf in range(2) if split>>leaf&1)
            channels.append((mask,[F(1),F(1,2),F(2,3),F(3,4)][(j+split+increment)%4]))
    assert len({s for s,_ in channels})==9
    check(4,channels)
assert (1-F(9,10)-F(9,10)+F(1,10))/4==F(-7,40)
for bad in ([1,0],[2,1],[1,-1],[1,2,3],[]):
    try: recover(bad)
    except ValueError: pass
    else: raise AssertionError(('accepted invalid input',bad))
print(json.dumps(counts,indent=2))
