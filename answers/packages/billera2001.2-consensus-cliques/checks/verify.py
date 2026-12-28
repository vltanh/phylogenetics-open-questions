"""Independent exact checks; none of these enumerate all tree-space geodesics."""
from fractions import Fraction as Q
from itertools import product, combinations
from random import Random
from collections import Counter
from consensus import compatible,recognize,solve
import json


def spider_sq(v,w):
    ray,r=v;ray2,r2=w
    return (r-r2)**2 if ray==ray2 or not r or not r2 else (r+r2)**2


def spider_cost(samples,ray,r):
    return sum((w*spider_sq((ray,r),(s,x)) for w,s,x in samples),Q(0))


def abstract_optimizer(samples):
    W=sum((w for w,s,x in samples),Q(0))
    groups=set(s for w,s,x in samples)
    choices=[(None,Q(0),spider_cost(samples,None,Q(0)))]
    for s in groups:
        signed=sum((w*x*(1 if t==s else -1) for w,t,x in samples),Q(0))
        r=max(Q(0),signed/W)
        choices.append((s,r,spider_cost(samples,s,r)))
    return min(x[2] for x in choices)


def random_laminar_fixture(seed):
    rng=Random(seed);taxa=list(range(7));A=[{0,1},{0,2},{1,2}];B=[{3,4},{3,5},{4,5}]
    entries=[]
    for i in range(3):
        edges=[{'clade':sorted(A[rng.randrange(3)]),'length':str(rng.randrange(1,8))},
               {'clade':sorted(B[rng.randrange(3)]),'length':str(rng.randrange(1,8))},
               {'clade':[0,1,2],'length':str(rng.randrange(1,8))},
               {'clade':[3,4,5],'length':str(rng.randrange(1,8))}]
        entries.append({'weight':str(rng.randrange(1,5)), 'splits':edges})
    return {'taxa':taxa,'trees':entries}


def run():
    counts=Counter()
    # All unlabeled simple graphs on <= 5 nodes: cluster graph iff no induced P3.
    for n in range(1,6):
        edgepairs=list(combinations(range(n),2))
        for bits in range(1<<len(edgepairs)):
            edges={e for i,e in enumerate(edgepairs) if bits>>i&1}
            adj=[set() for _ in range(n)]
            for a,b in edges:adj[a].add(b);adj[b].add(a)
            unused=set(range(n));comps=[]
            while unused:
                x=unused.pop();q=[x];comp={x}
                while q:
                    for z in adj[q.pop()] & unused:
                        unused.remove(z);q.append(z);comp.add(z)
                comps.append(comp)
            cluster=all(all((min(a,b),max(a,b)) in edges for a,b in combinations(c,2)) for c in comps)
            p3=any((b in adj[a] and c in adj[b] and c not in adj[a]) for a,b,c in product(range(n),repeat=3) if len({a,b,c})==3)
            assert cluster == (not p3)
            counts['graph_certificates']+=1
    # Full three-ray fixture: weighted majority may oppose count majority.
    example={'taxa':[0,1,2,3],'trees':[
      {'splits':[{'clade':[0,1],'length':'1'}]},
      {'splits':[{'clade':[0,1],'length':'1'}]},
      {'splits':[{'clade':[0,2],'length':'5'}]}]}
    r=solve(example)
    assert r['status']=='exact' and r['mean_splits']==[{'clade':[0,2],'length':'1'}]
    counts['frequency_reversal']+=1
    example['trees'][2]['splits'][0]['length']='2'
    assert solve(example)['mean_splits']==[]
    counts['exact_stickiness']+=1
    rng=Random(20261130)
    for q in range(2,9):
        for _ in range(200):
            samples=[(Q(rng.randrange(1,8)),rng.randrange(q),Q(rng.randrange(1,10))) for _ in range(12)]
            A=[sum((w*x for w,s,x in samples if s==j),Q(0)) for j in range(q)]
            total=sum(A,Q(0));W=sum((w for w,s,x in samples),Q(0))
            best=max(range(q),key=lambda j:A[j]);gap=2*A[best]-total
            candidate_spider=spider_cost(samples,best,max(Q(0),gap/W))
            assert candidate_spider==abstract_optimizer(samples)
            for _ in range(20):
                j=rng.randrange(q); t=Q(rng.randrange(0,200),10)
                assert candidate_spider<=spider_cost(samples,j,t)
                counts['random_candidate_comparisons']+=1
            counts['abstract_spider_optimizations']+=1
    for i in range(300):
        data=random_laminar_fixture(i)
        out=solve(data)
        assert out['status']=='exact'
        clades=[frozenset(e['clade']) for e in out['mean_splits']]
        assert all(compatible(a,b) for a,b in combinations(clades,2))
        for group in out['components']:
            a=list(map(Q,group['weighted_length_sums']));gap=Q(group['winning_margin'])
            assert gap==2*max(a)-sum(a)
            assert (group['selected'] is None)==(gap<=0)
        counts['two_component_tree_cases']+=1
    # A true P3 conflict fixture: A={0,1}, B={0,2}, C={1,3}.
    # A conflicts B, B and C are disjoint? B={0,2},C={1,3} disjoint => no;
    # choose A={0,1}, B={0,2}, C={0,3}; A~B, B~C, A~C (triangle).
    # Instead use A={0,1}, B={0,2}, C={1,2,3}: A~B, B subset C, A~C
    # Need A~B, B~C, A compatible C: A={0,1}, B={0,2}, C={0,1,3}.
    data={'taxa':list(range(5)), 'trees':[
        {'splits':[{'clade':[0,1],'length':'1'}]},
        {'splits':[{'clade':[0,2],'length':'1'}]},
        {'splits':[{'clade':[0,1,3],'length':'1'}]}]}
    test=solve(data)
    assert test['status']=='outside P3-free class',test
    p3=[frozenset(x) for x in test['induced_P3']]
    assert not compatible(p3[0],p3[1]) and not compatible(p3[1],p3[2]) and compatible(p3[0],p3[2])
    counts['P3_tree_obstruction']+=1
    return dict(counts)

if __name__=='__main__':print(json.dumps(run(),sort_keys=True,indent=2))
