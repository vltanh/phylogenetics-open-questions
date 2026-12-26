#!/usr/bin/env python3
"""Independent path and exact-rational checks."""
from fractions import Fraction as F
from itertools import product
import math
import random
from decimal import Decimal, localcontext
from certify import prepare, certify_correlations, from_sequences


def transition(p, x, y):
    return 1-p if x==y else p


def distances(edges, source):
    adj={}
    for u,v,l in edges:
        adj.setdefault(u,[]).append((v,l)); adj.setdefault(v,[]).append((u,l))
    out={source:0.0}; stack=[source]
    while stack:
        u=stack.pop()
        for v,l in adj[u]:
            if v not in out:
                out[v]=out[u]+l; stack.append(v)
    return out


def component(edges, u, v):
    adj={}
    for a,b,l in edges:
        if {a,b}=={u,v}: continue
        adj.setdefault(a,[]).append(b); adj.setdefault(b,[]).append(a)
    seen={u}; stack=[u]
    while stack:
        for z in adj.get(stack.pop(),[]):
            if z not in seen: seen.add(z); stack.append(z)
    return seen


def test_copy():
    checks=0
    # Enumerate an actual CFN star and many arbitrary descendant likelihood vectors.
    for pa,pb,pc in product([F(1,1000),F(1,200),F(199,20000),F(1,50)],
                             [F(1,10),F(1,8),F(1,4)], [F(1,10),F(1,8),F(1,4)]):
        if not pa*(1-pb)*(1-pc)<(1-pa)*pb*pc: continue
        for a,b in product([0,1],repeat=2):
            for h0,h1 in product([F(0),F(1,7),F(1),F(9)],repeat=2):
                if h0+h1==0: continue
                def lk(x):
                    return transition(pa,x,a)*transition(pb,x,b)*(transition(pc,x,0)*h0+transition(pc,x,1)*h1)
                assert lk(a)>lk(1-a)
                checks+=1
    for p1,p2,pb,pq in product([F(1,200),F(1,10)],repeat=4):
        probs={}
        for z in product([0,1],repeat=4):
            mass=F(1)
            for p,b in zip([p1,p2,pb,pq],z): mass*=p if b else 1-p
            probs[z]=mass
        assert sum(probs.values())==1
        spin=lambda b:1-2*b
        aq=sum(m*spin(z[1])*spin(z[3]) for z,m in probs.items())
        bq=sum(m*spin(z[0])*spin(z[2])*spin(z[3]) for z,m in probs.items())
        ab=sum(m*spin(z[0])*spin(z[1])*spin(z[2]) for z,m in probs.items())
        assert aq==(1-2*p2)*(1-2*pq)
        assert bq==(1-2*p1)*(1-2*pb)*(1-2*pq)
        assert ab==(1-2*p1)*(1-2*p2)*(1-2*pb)
        assert aq*bq/ab==(1-2*pq)**2
        checks+=4
    return checks


def trees():
    rng=random.Random(20261129)
    for n in range(3,14):
        for trial in range(4):
            edges=[('a0','i0',.1),('a1','i0',.13),('a2','i0',.08)]
            for k in range(3,n):
                j=rng.randrange(len(edges)); u,v,L=edges.pop(j)
                new=f'i{k-2}'
                edges.extend([(u,new,L*.43),(new,v,L*.57),(new,f'a{k}',rng.uniform(.03,.3))])
            yield edges, rng


def test_certificate():
    exact, intervals, passes=0,0,0
    for edges,rng in trees():
        adj,parent,order,weights,alpha,alpha_hi,masses=prepare(edges)
        weights={a:rng.uniform(.1,3) for a in weights}
        adj,parent,order,weights,alpha,alpha_hi,masses=prepare(edges,weights)
        all_dist={u:distances(edges,u) for u in adj}
        for (u,v),A in alpha.items():
            side=component(edges,u,v)
            direct=sum(w*math.exp(-2*all_dist[u][a]) for a,w in weights.items() if a in side)
            assert math.isclose(A,direct,rel_tol=1e-11,abs_tol=1e-12)
            assert math.isclose(masses[u,v],sum(w for a,w in weights.items() if a in side),rel_tol=1e-11)
            passes+=2
        for u,v,L in edges:
            left=component(edges,u,v)
            for fraction in [.2,.5,.8]:
                x=fraction*L; p=.07
                dq={a:p+(x+all_dist[u][a] if a in left else L-x+all_dist[v][a]) for a in weights}
                corr={a:math.exp(-2*d) for a,d in dq.items()}
                result=certify_correlations(edges,corr,weights=weights)
                assert result['status']=='certified'
                assert len(result['accepted'])==1 and result['accepted'][0]['edge']==[u,v]
                record=result['accepted'][0]
                assert abs(record['coordinate_interval'][0]-x)<1e-10
                assert abs(record['pendant_interval'][0]-p)<1e-10
                exact+=1
                # A perturbation of every leaf correlation by at most eta bounds
                # every convex directional average, regardless of dependence.
                for eta in [.0001,.01,.1]:
                    noisy={a:c+rng.uniform(-eta,eta) for a,c in corr.items()}
                    result=certify_correlations(edges,noisy,eta,weights)
                    assert all(z['edge']==[u,v] for z in result['accepted'])
                    for z in result['accepted']:
                        assert z['coordinate_interval'][0]-1e-10 <= x <= z['coordinate_interval'][1]+1e-10
                    intervals+=1
    return exact,intervals,passes


def test_boundaries():
    with localcontext() as ctx:
        ctx.prec = 95
        L = Decimal("0.25")
        tree = [("a", "b", L)]
        half = (-2*L).exp()
        for x in (Decimal(0), Decimal("1e-15"), L/2, L):
            correlations = {"a": (-2*x).exp(), "b": (-2*(L-x)).exp()}
            result = certify_correlations(tree, correlations, Decimal("1e-90"))
            edge = result["edges"][0]
            lo, hi = edge["coordinate_interval"]
            assert Decimal(lo) <= x <= Decimal(hi)
            assert edge["accepted"] == (0 < x < L)
        assert certify_correlations(tree, {"a": 0, "b": half})["status"] == "abstain"
        m = 20000
        data = {"edges": tree, "query": "0"*m, "sequences": dict.fromkeys("ab", "0"*18000+"1"*2000)}
        result = from_sequences(data)
        assert result["status"] == "certified"
        assert Decimal(result["correlation_radius"]) >= (2*Decimal(80).ln()/m).sqrt()
        assert from_sequences(dict(data, query="0", sequences={"a":"0","b":"0"}))["status"] == "abstain"
        for bad in [float("nan"), float("inf"), True]:
            try:
                certify_correlations(tree, {"a": bad, "b": 1})
            except ValueError:
                continue
            raise AssertionError("Expected invalid correlation rejection")


def main():
    test_boundaries()
    copy=test_copy()
    exact,intervals,passes=test_certificate()
    print(f'PASS: {copy} exact CFN/likelihood checks; {exact} population placements; '
          f'{intervals} dependent perturbation certificates; {passes} independent path/DP checks')

if __name__=='__main__': main()
