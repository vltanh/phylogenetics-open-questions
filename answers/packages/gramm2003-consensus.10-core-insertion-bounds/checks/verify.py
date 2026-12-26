#!/usr/bin/env python3
"""Independent literal-tree and exact-rational checks; not a proof substitute."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from math import ceil
from random import Random
import json
from pathlib import Path
import core_bounds as cb


@lru_cache(None)
def rooted(labels):
    if len(labels) == 1:
        return (labels[0],)
    out = []
    first, rest = labels[0], labels[1:]
    for mask in range(1 << len(rest)):
        left = (first,) + tuple(x for i, x in enumerate(rest) if mask >> i & 1)
        right = tuple(x for i, x in enumerate(rest) if not (mask >> i & 1))
        if not right:
            continue
        for a in rooted(left):
            for b in rooted(right):
                out.append((a, b))
    return tuple(out)


def clusters(tree):
    if isinstance(tree, int):
        return {tree}, []
    a, aa = clusters(tree[0]); b, bb = clusters(tree[1])
    return a | b, aa + bb + [a, b]


def split_code(q, side):
    a, b, c, d = q
    s = frozenset(side)
    if s in (frozenset((a, b)), frozenset((c, d))): return 0
    if s in (frozenset((a, c)), frozenset((b, d))): return 1
    if s in (frozenset((a, d)), frozenset((b, c))): return 2
    raise AssertionError('not a two-element side')


def independent_profiles(n):
    qs = tuple(combinations(range(n), 4))
    out = []
    for tree in rooted(tuple(range(1, n))):
        _, sides = clusters(tree)
        p = {}
        for q in qs:
            codes = {split_code(q, set(q) & side) for side in sides if len(set(q) & side) == 2}
            assert len(codes) == 1
            p[q] = codes.pop()
        out.append(p)
    return out


def graph_profile(tree, n):
    adj = {}
    for u,v in tree:
        adj.setdefault(u, set()).add(v); adj.setdefault(v, set()).add(u)
    sides = []
    for u,v in tree:
        seen={u}; stack=[u]
        while stack:
            z=stack.pop()
            for w in adj[z]:
                if (z,w) in ((u,v),(v,u)) or w in seen: continue
                seen.add(w);stack.append(w)
        sides.append(seen & set(range(n)))
    out={}
    for q in combinations(range(n),4):
        choices={split_code(q,set(q)&s) for s in sides if len(set(q)&s)==2}
        assert len(choices)==1
        out[q]=choices.pop()
    return out


def conflict_count_bound(n, costs):
    # Published Wu--You--Lin bound: local incompatible triples through an anchor
    # divided by 6(n-4). Apply its strongest anchor and integer ceiling.
    qinput={q:min(range(3),key=row.__getitem__) for q,row in costs.items()}
    count=[0]*n
    for y in combinations(range(n),5):
        ps=cb.five_profiles(y)
        for triple in combinations(tuple(combinations(y,4)),3):
            if not any(all(p[q]==qinput[q] for q in triple) for p in ps):
                for a in y: count[a]+=1
    return max(ceil(F(v,6*(n-4))) for v in count),count


def main():
    rng=Random(20261129)
    checks={'tree_profiles':0,'conditional_exactness':0,'general_core_optima':0,
            'attaining_graphs':0,'updates':0,'safe_exclusions':0,'pruning_instances':0}
    profiles={n:independent_profiles(n) for n in range(4,8)}
    for n,ps in profiles.items():
        assert len({tuple(p.values()) for p in ps})==len(ps)
        got={tuple(cb.profile(t,tuple(range(n))).values()) for t in cb.trees(tuple(range(n)))}
        assert got=={tuple(p.values()) for p in ps}
        checks['tree_profiles']+=len(ps)
    examples=[]
    for n,trials in [(5,12),(6,8),(7,3)]:
        qs=tuple(combinations(range(n),4))
        for rep in range(trials):
            costs={q:tuple(F(rng.randrange(-3,10),rng.randrange(1,5)) for _ in range(3)) for q in qs}
            b=cb.Core4Bounds(n,costs)
            baseline,res=cb.normalize(costs)
            opt=min(sum(costs[q][p[q]] for q in qs) for p in profiles[n])
            assert b.lower_bound()<=opt
            for h in qs:
                chosen=[q for q in qs if len(set(q)&set(h))>=3]
                for t in range(3):
                    exact=baseline+min(sum(res[q][p[q]] for q in chosen) for p in profiles[n] if p[h]==t)
                    assert b.conditional(h,t)==exact
                    checks['conditional_exactness']+=1
            for r in range(3,min(n,6)+1):
                core=tuple(sorted(rng.sample(range(n),r)))
                chosen=[q for q in qs if len(set(q)&set(core))>=3]
                exact=baseline+min(sum(res[q][p[q]] for q in chosen) for p in profiles[n])
                answer,tree=cb.core_optimum(n,core,costs)
                assert answer==exact
                pp=graph_profile(tree,n)
                assert baseline+sum(res[q][pp[q]] for q in chosen)==answer
                checks['general_core_optima']+=1; checks['attaining_graphs']+=1
            if n==6 and rep<4:
                budget=opt+1
                result=b.prune(budget)
                survivors=[p for p in profiles[n] if sum(costs[q][p[q]] for q in qs)<=budget]
                assert survivors and not result['infeasible']
                for h,t in result['excluded']:
                    assert all(p[h]!=t for p in survivors)
                    checks['safe_exclusions']+=1
                checks['pruning_instances']+=1
    # Incremental updates use signs and rational denominators, including change
    # of which state achieves the independent row minimum.
    n=8;qs=tuple(combinations(range(n),4)); costs={q:(F(0),F(1),F(2)) for q in qs}
    b=cb.Core4Bounds(n,costs)
    for _ in range(40):
        q=rng.choice(qs);new=tuple(F(rng.randrange(-10,20),rng.randrange(1,8)) for _ in range(3))
        affected=b.update(q,new);costs[q]=new
        fresh=cb.Core4Bounds(n,costs)
        assert b.baseline==fresh.baseline and b.star==fresh.star
        assert len(affected)==4*(n-4)+1
        checks['updates']+=1
    # A reproducible complete unweighted instance improving the published
    # conflict-count bound; no empirical runtime claim is inferred.
    n=6;qs=tuple(combinations(range(n),4))
    for attempt in range(300):
        input_codes=[rng.randrange(3) for q in qs]
        costs={q:tuple(F(t!=a) for t in range(3)) for q,a in zip(qs,input_codes)}
        b=cb.Core4Bounds(n,costs)
        old,counts=conflict_count_bound(n,costs)
        opt=min(sum(costs[q][p[q]] for q in qs) for p in profiles[n])
        if b.lower_bound()>old:
            examples.append({'name':'complete_unweighted_strict_improvement','n':n,'input_codes':input_codes,
                             'supports':[list(q) for q in qs],'independent_minima':0,
                             'conflict_count_bound':old,'anchor_conflict_counts':counts,
                             'core_bound':str(b.lower_bound()),'optimum':str(opt)})
            break
    assert examples
    # Weighted all-n core class: center ab|cd, and each outside leaf prefers
    # the four-arm vector (0,1,2,2), which is distance one from allowed vectors.
    # Weights 2,3,5,7 force exact per-leaf cost 2 (the first two coordinates
    # must agree under center state 0). Fixing the center costs 100 per error.
    n=9;h=(0,1,2,3);qs=tuple(combinations(range(n),4));costs={q:(F(0),)*3 for q in qs}
    costs[h]=(F(0),F(100),F(100))
    for x in range(4,n):
        arms=[tuple(sorted(tr+(x,))) for tr in combinations(h,3)]
        for q,w,desired in zip(arms,(2,3,5,7),(0,1,2,2)):
            costs[q]=tuple(F(0 if t==desired else w) for t in range(3))
    b=cb.Core4Bounds(n,costs);answer,tree=cb.core_optimum(n,h,costs)
    pp=graph_profile(tree,n);actual=sum(costs[q][pp[q]] for q in qs)
    assert b.conditional(h,0)==10 and answer==actual==10
    examples.append({'name':'weighted_independent_insertions','n':n,'core':[0,1,2,3],
                     'cost_per_outside_leaf':2,'optimum':str(answer),'independent_minima':0,
                     'wrong_center_bounds':[str(b.conditional(h,t)) for t in (1,2)]})
    output={'checks':checks,'examples':examples,'status':'passed; exact finite checks, no Lean execution'}
    destination=Path(__file__).with_name('verification-results.json')
    destination.write_text(json.dumps(output,indent=2)+'\n')
    print(json.dumps(output,indent=2))

if __name__=='__main__':main()
