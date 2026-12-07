"""Generate small labelled DAGs by leaf insertion; prune/suppress for every binet."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations
from pathlib import Path
from random import Random
import sys

sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from sampler import Sampler, graph


def canonical(g):
    out = {}
    for u,v in g['arcs']:
        out.setdefault(u,[]).append(v)
    @lru_cache(None)
    def key(u):
        if u in g['leaves']:
            return (0,g['leaves'][u])
        return (1,tuple(sorted(key(v) for v in out[u])))
    names = [key(v) for v in set(out) | set(g['leaves'])]
    assert len(names) == len(set(names))
    return key(g['root'])


def expand(g, label):
    edges = set(g['arcs'])
    leaves = g['leaves']
    root = g['root']
    v = max({root}|set(leaves)|{x for e in edges for x in e}) + 1
    leaf, t, h = v+1,v+2,v+3
    for p,c in [(-1,root)] + list(edges):
        retained = edges - {(p,c)}
        if p >= 0: retained.add((p,v))
        for replacement in (((v,c),(v,leaf)), ((v,t),(v,h),(t,h),(t,c),(h,leaf)),
                            ((v,t),(v,h),(t,h),(t,leaf),(h,c))):
            # Subdivision maintains level one; a newly inserted triangle may
            # only grow on a bridge (including the stem), avoiding a shared cycle.
            if len(replacement)>2 and p>=0:
                undirected = {}
                for a,b in edges-{(p,c)}:
                    undirected.setdefault(a,[]).append(b)
                    undirected.setdefault(b,[]).append(a)
                stack, seen = [p],{p}
                while stack:
                    for z in undirected.get(stack.pop(),[]):
                        if z not in seen: seen.add(z); stack.append(z)
                if c in seen: continue
            yield dict(root=root if p>=0 else v,leaves={**leaves,leaf:label},
                       arcs=retained | set(replacement))


def stat(g):
    edges = set(g['arcs'])
    indeg = Counter(v for u,v in edges)
    outdeg = Counter(u for u,v in edges)
    assert all(indeg[v]==1 and outdeg[v]==0 for v in g['leaves']) or len(g['leaves'])==1
    root = g['root']
    assert indeg[root]==0 and (outdeg[root]==2 or len(g['leaves'])==1)
    assert all((indeg[u],outdeg[u]) in {(1,2),(2,1)} for u in set(outdeg) - {root})
    r = sum(v==2 for v in indeg.values())
    b = 0
    for a,c in combinations(g['leaves'],2):
        live = {a,c}
        while True:
            extra = {u for u,v in edges if v in live}
            if extra <= live: break
            live |= extra
        kept = {(u,v) for u,v in edges if u in live and v in live}
        while True:
            for v in live-{a,c}:
                parents = [u for u,w in kept if w==v]
                children = [u for w,u in kept if w==v]
                if len(parents)<=1 and len(children)==1:
                    kept.remove((v,children[0]))
                    if parents:
                        kept.remove((parents[0],v))
                        kept.add((parents[0],children[0]))
                    live.remove(v)
                    break
            else: break
        b += any(x==2 for x in Counter(v for _,v in kept).values())
    return (r,b)


def run():
    dp = Sampler(9)
    start = dict(root=0,leaves={0:0},arcs=[])
    instances = {canonical(start):start}
    rng = Random(319)
    all_strata = set()
    for n in range(1,5):
        if n>1:
            raw = {}
            for g in instances.values():
                for h in expand(g,n-1):
                    # All permutations are needed only to vary which label was last.
                    for other in range(n):
                        labels = {v:(other if t==n-1 else n-1 if t==other else t) for v,t in h['leaves'].items()}
                        cand = {**h,'leaves':labels}
                        raw[canonical(cand)] = cand
            instances = raw
        counts = Counter(map(stat,instances.values()))
        assert counts == dp.counts['N',n]
        sampler=Sampler(n)
        for key in counts:
            for j in range(8):
                g = graph(sampler.sample(stratum=key,rng=rng))
                assert canonical(g) in instances and stat(g)==key
        print('n',n,'exact independent labelled topologies',len(instances),'strata',len(counts))
        all_strata.update((n,key) for key in counts)
    for n in range(5,10):
        sampler=Sampler(n)
        for key in sampler.counts['N',n]:
            assert stat(graph(sampler.sample(stratum=key,rng=rng))) == key
            all_strata.add((n,key))
    plain=Sampler(50,refined=False)
    assert sum(dp.counts['N',9].values()) == plain.counts['N',9][0,0]
    wide=graph(plain.sample(rng=rng))
    assert len(wide['leaves'])==50
    for _ in range(10):
        assert stat(graph(dp.sample(masses={(0,0):1,(1,8):2},rng=rng))) in {(0,0),(1,8)}
    for args in ({'stratum':(200,100)}, {'masses':{}}, {'masses':{(1,0):1}}):
        try: dp.sample(**args)
        except ValueError: continue
        raise AssertionError('bad support accepted')
    print(len(all_strata),'nonempty strata exercised through n=9; 50-taxon uniform graph generated')


if __name__=='__main__':
    run()
