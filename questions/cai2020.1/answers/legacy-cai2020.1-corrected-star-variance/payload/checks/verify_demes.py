#!/usr/bin/env python3
"""Independent labelled and unlabelled CTMC checks and the whole six-taxon
three-locus experiment, using all 105^3 ordered datasets with exact weights."""
from fractions import Fraction as F
from functools import lru_cache
from math import comb
from itertools import combinations
import labelled_demes as lab
import shape_demes as shp
import tree_weights as tw
from finite_loci import baseline,outlier_rule

@lru_cache(None)
def check_state(a,b):
    q=comb(len(a),2)+comb(len(b),2);c=dict(shp.during(a,b))
    assert sum(c.values())==shp.eventual(shp.forest(a+b))
    nexts=[(shp.merge(a,i,j),b) for i in range(len(a)) for j in range(i+1,len(a))]
    nexts +=[(a,shp.merge(b,i,j)) for i in range(len(b)) for j in range(i+1,len(b))]
    for r in range(16):
        assert F(q-r)*c.get(r,F())==sum((dict(shp.during(x,y)).get(r,F()) for x,y in nexts),F())
        if r>q:assert not c.get(r,F())
    for x,y in nexts:check_state(x,y)
    return True

mixture={}
for k in range(7):
    a=(shp.LEAF,)*k;b=(shp.LEAF,)*(6-k)
    assert check_state(a,b)
    p=dict(shp.during(a,b))
    la=tuple(('l',i) for i in range(k));lb=tuple(('l',i) for i in range(k,6))
    assert p==lab.poly(la,lb)
    for r,v in p.items():mixture[r]=mixture.get(r,F())+F(comb(6,k),64)*v
mixture={k:v for k,v in mixture.items() if v}
assert mixture=={0:F(31,160),2:F(3,64),4:F(-3,32),6:F(1,16),10:F(-3,320)}
x=F(1,3);b=sum((v*x**r for r,v in mixture.items()),F())
assert b==F(3895,19683)
assert F(1,5)-b==(1-x*x)**3*(2-9*x*x-3*x**4)/320==F(208,98415)
print('PASS: seven labelled/shape CTMC polynomials; all',check_state.cache_info().currsize,'reachable shape certificates')

# Deduplicate all rooted topologies by their genuine unrooted edge splits.
full=set(range(6))
def split_key(t):
    if isinstance(t,int):return frozenset()
    out=set()
    def visit(u):
        if isinstance(u,int):return
        for v in u:
            s=tw.taxa(v)
            if 2<=len(s)<=4:
                z=sum(1<<i for i in s);out.add(min(z,63^z))
            visit(v)
    visit(t)
    assert len(out)==3
    return tuple(sorted(out))
reps={split_key(t):t for t,_ in tw.trees(tuple(range(6)))}
assert len(reps)==105
quartets=list(combinations(range(6),4));q=(0,1,2,3);r=(0,1,4,5)
counts={True:[0]*9,False:[0]*9};genes=[]
for splits,t in reps.items():
    balanced=all(min(s.bit_count(),(63^s).bit_count())==2 for s in splits)
    counts[balanced][3*tw.outcome(t,q)+tw.outcome(t,r)]+=1
    vec=[tw.outcome(t,z) for z in quartets]
    masks=tuple(sum(1<<i for i,v in enumerate(vec) if v==c) for c in range(3))
    genes.append((masks,3 if balanced else 2,11685 if balanced else 7894))
assert counts[True]==[3,1,1,1,2,2,1,2,2]
assert counts[False]==[14,8,8,8,11,11,8,11,11]
assert sum(g[1] for g in genes)==225 and sum(g[2] for g in genes)==885735
print('PASS: the 15/90 unrooted shape orbits and their exact quartet tables')

# Full source statistic at m=3: Pearson and G reject exactly constant categories.
for method in ['pearson','g']:
    rule=outlier_rule(3,method)
    for a in range(4):
        for c in range(4-a):
            d=3-a-c
            assert rule((a,c,d))==(3 in (a,c,d))

es=[0,0];es2=[0,0]
for ma,sa,na in genes:
    for mb,sb,nb in genes:
        pair=tuple(a&bb for a,bb in zip(ma,mb));sw=sa*sb;nw=na*nb
        for mc,sc,nc in genes:
            S=((pair[0]&mc[0])|(pair[1]&mc[1])|(pair[2]&mc[2])).bit_count()
            es[0]+=sw*sc*S;es2[0]+=sw*sc*S*S
            es[1]+=nw*nc*S;es2[1]+=nw*nc*S*S
alpha=F(1,20);moments=[]
for i,D in enumerate((225,885735)):
    mean=F(es[i],D**3);second=F(es2[i],D**3)
    assert mean==F(15,9)
    variance=(second-mean*mean)/(15*alpha*(1-alpha))
    centred=(second-30*alpha*mean+225*alpha*alpha)/(15*alpha*(1-alpha))
    moments.append((variance,centred))
star=baseline(6,3)
assert moments[0]==(star['variance'],star['second_moment'])
gap=F(2457763055567872,2444957193623956875)
assert moments[0][0]-moments[1][0]==gap==moments[0][1]-moments[1][1]
print('PASS: all 2 x 105^3 weighted complete datasets; exact variance/second-moment gap',gap)
print('star variance',moments[0][0],'network variance',moments[1][0])
