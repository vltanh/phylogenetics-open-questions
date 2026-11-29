#!/usr/bin/env python3
"""Independent finite tree and exact-rational marginal checks; no proof claims."""
from amalgamate import *
from functools import lru_cache
from itertools import combinations, product

@lru_cache(None)
def trees(labels):
    if len(labels)==1:return (labels[0],)
    first=labels[0];others=labels[1:];result=[]
    for k in range(len(others)):
        for subset in combinations(others,k):
            left=(first,)+subset;right=tuple(x for x in others if x not in subset)
            for a in trees(tuple(sorted(left))):
                for b in trees(tuple(sorted(right))):result.append(canonical((a,b)))
    return tuple(result)

def marginal(p,keep):
    q={}
    for t,m in p.items():
        s=restrict(t,keep);q[s]=q.get(s,F(0))+m
    return q

def kl(p,q):
    return sum(float(m)*log(float(m/q[t])) for t,m in p.items() if m)

ndec=0
for n in range(1,7):
    ls=tuple(map(str,range(n)))
    for t in trees(ls):
        for k in range(1,n+1):
            for c in combinations(ls,k):
                d=decompose(t,set(c))
                assert decode(d)==t
                assert d.core==restrict(t,set(c))
                ndec+=1

nmerge=0
core={'a','b','c'}
sets=[core|{x} for x in ['x','y','z']]
for ts in product(*(trees(tuple(sorted(s))) for s in sets)):
    if len({restrict(t,core) for t in ts})!=1:continue
    g=decode(glue([decompose(t,core) for t in ts]))
    for t,s in zip(ts,sets):assert restrict(g,s)==t
    assert len(leaves(g))==len(set(leaves(g)))==6
    nmerge+=1

rng=random.Random(82219);npost=0;nfiller=0
for k in [1,2,3,4]:
    for trial in range(30):
        analyses=[]
        for i in range(k):
            labels=tuple(sorted(core|{f'p{i}'}))
            candidates=trees(labels)
            chosen=rng.sample(list(candidates),rng.randrange(1,5))
            counts=[rng.randrange(1,6) for _ in chosen];z=sum(counts)
            analyses.append({'weight':str(i+1),'posterior':[{'tree':t,'mass':str(F(c,z))}for t,c in zip(chosen,counts)]})
        sam=OptimalSampler(analyses);q=sam.enumerate()
        assert sum(q.values())==1
        loss=0.0
        for i,(p,keep,w) in enumerate(zip(sam.post,sam.taxa,sam.weights)):
            marg=marginal(q,keep)
            for s,r in sam.r.items():
                for t,m in sam.conditionals[i][s]:assert marg[t]==r*m
                if s not in sam.marg[i]:nfiller+=1
            loss+=float(w)*kl(p,marg)
        assert abs(loss-sam.minimum)<1e-12,(loss,sam.minimum)
        npost+=1

# The two analyses can have disjoint core supports. Forward KL remains finite,
# but every optimum must put mass on locally unseen core topologies.
a=canonical((('a','b'),('c','x')));b=canonical((('a','c'),('b','y')))
sam=OptimalSampler([{'posterior':[{'tree':a,'mass':'1'}]}, {'posterior':[{'tree':b,'mass':'1'}]}])
assert abs(sam.minimum-log(2))<1e-12
for p in sam.conditionals:assert set(p)==set(sam.r)
assert all(marginal(sam.enumerate(),s)!=p for s,p in zip(sam.taxa,sam.post))
print(json.dumps({'decomposition_checks':ndec,'three_petal_gluings':nmerge,
                  'exact_posterior_checks':npost,'missing_core_fillers_checked':nfiller,
                  'disjoint_support_optimum':'log(2)','status':'passed'},indent=2))
