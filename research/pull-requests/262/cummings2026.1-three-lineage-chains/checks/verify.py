#!/usr/bin/env python3
"""Independent exact genealogy enumeration against the claimed kernel identities."""
from fractions import Fraction as Q
from itertools import product
from forest_oracle import forest,node,cycle,coal,compose,actual_quintets
from compress import coordinates,kernel,compress
import json

states=[(0,1,2)]+[forest([node(a,b),c]) for a,b,c in [(0,1,2),(0,2,1),(1,2,0)]]
states += [forest([node(node(a,b),c)]) for a,b,c in [(0,1,2),(0,2,1),(1,2,0)]]
params=list(product([Q(1,4),Q(1,2),Q(3,4)],repeat=3))
checks=0
for C in params:
    a,b=coordinates(*C);K=kernel(a,b)
    for i,F in enumerate(states):
        law=cycle(F,*C)
        assert sum(law.values())==1 and set(law)<=set(states)
        for j,G in enumerate(states):assert law.get(G,Q(0))==K[i][j];checks+=1

pairs=0
for C,D in product(params[::3],repeat=2):
    a,b=coordinates(*C);c,d=coordinates(*D);K=kernel(a*c,b*d)
    for i,F in enumerate(states):
        L=compose(F,C,D);R=compose(F,D,C)
        assert L==R
        for j,G in enumerate(states):assert L.get(G,Q(0))==K[i][j];pairs+=1

mimics=0
for r in [Q(1,10),Q(1,5),Q(3,10),Q(2,5)]:
    den=1+6*r*r;x=(1+6*r**3)/den;y=(1-6*r**3)/den;a=(1+3*r*r)/den
    assert 0<x<1 and 0<y<1
    assert coordinates(Q(1,2),x,y)==(a,a**3)
    for F in states:assert cycle(F,Q(1,2),x,y)==coal(F,a);mimics+=1

C=(Q(1,2),Q(1,2),Q(1,2));D=(Q(1,2),Q(1,4),Q(3,4))
u=actual_quintets(C,D);v=actual_quintets(D,C)
def middle(q):return 4 not in set(q[0]+q[1])
p=sum(w for q,w in u.items() if middle(q));q=sum(w for t,w in v.items() if middle(t))
assert p-q==Q(4705859,206158430208)
assert all(u[t]>0 and v[t]>0 for t in u)
# All three E-middle topologies have equal positive difference; the other twelve
# have equal opposite difference, as the surrounding four-taxon symmetry predicts
# for the difference (not necessarily for each full gene distribution).
assert {u[t]-v[t] for t in u if middle(t)}=={Q(4705859,618475290624)}
assert {u[t]-v[t] for t in u if not middle(t)}=={-Q(4705859,2473901162496)}
image_checks=0
for x,y in product([Q(i,10) for i in range(1,10)],repeat=2):
    a,b=coordinates(Q(1,2),x,y);S=4*a-2;D=32*b-S**3-12*S
    assert S==x+y and D==3*S*(x-y)**2
    assert 0<S<2 and 0<=D<3*S**3 and D<3*S*(2-S)**2
    assert D/(3*S)==(x-y)**2
    image_checks+=1
witness=compress([{'g':'1/2','x':'9/10','y':'7/10'},{'edge':'99/100'},
                  {'g':'1/2','x':'9/10','y':'7/10'}])
assert witness['A']=='8019/10000' and witness['B']=='130688602011/250000000000'
assert witness['half_inheritance_cycle_certificate']['radicand']=='7435948163/56606250000'
assert not witness['edge_equivalent']
report={'half_image_inverses':image_checks,'open_count_witness':True,'routing_entries':checks,'composition_entries':pairs,'positive_mimic_forest_laws':mimics,
        'actual_quintet_topologies':len(u),'full_quintet_middle_gap':str(p-q),
        'conditional_four_lineage_gap':'4705859/201326592','all_exact':True}
print(json.dumps(report,indent=2))
