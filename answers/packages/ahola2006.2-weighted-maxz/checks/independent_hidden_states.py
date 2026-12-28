from fractions import Fraction as F
from itertools import product

H=((1,1,1,1),(1,1,-1,-1),(1,-1,1,-1),(1,-1,-1,1))
rates=(0,2,3,4)
edges=((0,1,F(1,2)),(1,2,F(2,3)),(1,3,F(3,4)),(0,4,F(4,5)))
leaves=(2,3,4)
weights=(F(1,2),F(1,3),F(1,6))

def transition(x):
    return [[sum(F(H[k][a]*H[k][b],4)*x**rates[k] for k in range(4))
             for b in range(4)] for a in range(4)]

P=[transition(x) for _,_,x in edges]
for p in P:
    assert all(sum(row)==1 and min(row)>=0 for row in p)
joint={}
for states in product(range(4),repeat=5):
    prob=F(1,4)
    for (u,v,_),p in zip(edges,P): prob*=p[states[u]][states[v]]
    out=tuple(states[u] for u in leaves)
    joint[out]=joint.get(out,F(0))+prob
assert sum(joint.values())==1

path_factor=((F(1),F(2,3)*F(3,4),F(2,3)*F(1,2)*F(4,5)),
             (F(2,3)*F(3,4),F(1),F(3,4)*F(1,2)*F(4,5)),
             (F(2,3)*F(1,2)*F(4,5),F(3,4)*F(1,2)*F(4,5),F(1)))
factors={r:sum(weights[i]*weights[j]*path_factor[i][j]**r
               for i in range(3) for j in range(3)) for r in rates[1:]}
for a in range(1,4):
    for b in range(1,4):
        exact=sum(p*sum(weights[i]*H[a][s[i]] for i in range(3))
                  *sum(weights[i]*H[b][s[i]] for i in range(3)) for s,p in joint.items())
        assert exact==(factors[rates[a]] if a==b else 0)
assert factors[2]>factors[3]>factors[4]

scores=[tuple(int(a==b) for a in range(4)) for b in range(4)]
scores += [H[1],H[2],H[3],(0,1,2,4),(-2,0,1,3)]
ratios=[]
for g in scores:
    mean=sum(g)/F(4); var0=sum((F(x)-mean)**2 for x in g)/4
    var=sum(p*(sum(weights[i]*g[s[i]] for i in range(3))-mean)**2 for s,p in joint.items())
    coeff=[sum(F(g[a]*H[k][a],4) for a in range(4)) for k in range(1,4)]
    predicted=sum(c*c*factors[rates[k]] for k,c in enumerate(coeff,1))
    assert var==predicted
    assert factors[4]*var0<=var<=factors[2]*var0
    ratios.append(var/var0)
assert len(set(ratios[:4]))==1
assert len(set(ratios[4:7]))==3
print('Exact independent audit: 1,024 hidden-state assignments, 64 leaf patterns, 9 modal covariances, 9 score variances/envelopes.')
print('Common indicator-row variance ratio:',ratios[0])
print('Distinct mode ratios:',[factors[r] for r in rates[1:]])
