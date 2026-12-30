#!/usr/bin/env python3
"""Independent literal LCA scores audit the kernel, factor lifts and subset DP."""
from __future__ import annotations
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
from random import Random
from collections import Counter
import json
from mdc_kernel import (freeze, canonical, leaves, clusters as clades, proper, lineage_count,
                        dc, total, profile, factorize, kernel, local_dp, solve,
                        lift, graft, children, lift_kernel_solution, solve_incomplete,
                        representative, terminal_cost, validate)

@lru_cache(None)
def trees(xs):
    xs = tuple(xs)
    if len(xs) == 1:
        return (xs[0],)
    ans=[]
    tail=xs[1:]
    for mask in range(1 << len(tail)):
        aa=(xs[0],)+tuple(tail[j] for j in range(len(tail)) if mask & (1<<j))
        bb=tuple(tail[j] for j in range(len(tail)) if not mask & (1<<j))
        if not bb: continue
        for a,b in product(trees(aa),trees(bb)):
            ans.append(canonical(a,b))
    return tuple(ans)


def lca_cost(g,s):
    """Path lengths of actual edge embeddings minus occupied species edges."""
    descendants={}
    depth={}
    def ss(t,path):
        depth[path]=len(path)
        if isinstance(t,str):
            descendants[t]=path
        else:
            ss(t[0],path+(0,));ss(t[1],path+(1,))
    ss(s,())
    def lca(paths):
        pref=list(paths[0])
        for path in paths[1:]:
            while tuple(pref)!=path[:len(pref)]:pref.pop()
        return tuple(pref)
    value=0
    def gg(t):
        nonlocal value
        if isinstance(t,str):return [descendants[t]],descendants[t]
        la,a=gg(t[0]);lb,b=gg(t[1]);ls=la+lb;r=lca(ls)
        value+=len(a)+len(b)-2*len(r)
        return ls,r
    gg(g)
    return value-(2*len(descendants)-2)


def restrict_species(s, observed):
    if isinstance(s, str):
        return s if s in observed else None
    a, b = (restrict_species(child, observed) for child in s)
    if a is None:
        return b
    if b is None:
        return a
    return canonical(a, b)


def test_incomplete(rng, counts):
    def check(gs):
        xs = tuple(sorted(frozenset().union(*(leaves(g) for g in gs))))
        def score(s):
            return sum(lca_cost(g, restrict_species(s, leaves(g))) for g in gs)
        values = [score(s) for s in trees(xs)]
        opt = min(values)
        for k in {max(0, opt - 1), opt, opt + 1}:
            for h in {None, 1, len(gs)}:
                got = solve_incomplete(gs, k, h)
                assert (got['kind'] == 'yes') == (opt <= k)
                if opt <= k:
                    assert score(got['tree']) == got['score'] == opt
                    assert leaves(got['tree']) == frozenset(xs)
                    assert got['number_of_optima'] == values.count(opt)
                counts['incomplete_budget_checks'] += 1

    def pool(xs):
        return [g for i in range(1, len(xs) + 1)
                for subset in combinations(xs, i) for g in trees(subset)]

    for gs in combinations_with_replacement(pool('abcd'), 2):
        check(gs)
    larger = pool('abcde')
    for _ in range(100):
        check([rng.choice(larger) for _ in range(rng.randint(1, 6))])
    check([('a', ('b', 'c')), ('b', ('c', 'a')), ('c', ('a', 'b')), 'd', 'e'])
    # Repeated labels can charge terminal branches even at the optimum.
    check([('x', 'x')])
    check([(('a', 'b'), ('a', 'c'))])
    check([(('a', 'b'), ('a', 'c')), (('c', 'd'), ('b', 'd')), 'e'])
    check([(('a', 'a'), ('b', 'b')), (('a', 'b'), ('a', 'b'))])

    def copy_tree():
        labels = [rng.choice('abcde') for _ in range(rng.randint(1, 10))]
        while len(labels) > 1:
            rng.shuffle(labels)
            labels.append(canonical(labels.pop(), labels.pop()))
        return labels[0]

    for _ in range(150):
        gs = [copy_tree() for _ in range(rng.randint(1, 5))]
        check(gs)
        for g in gs:
            t = representative(g)
            validate(t)
            assert leaves(t) == leaves(g)
            xs = tuple(sorted(leaves(g)))
            for j in range(len(xs) + 1):
                for subset in combinations(xs, j):
                    assert lineage_count(t, subset) <= lineage_count(g, subset)
            for s in trees(xs):
                assert lca_cost(t, s) + terminal_cost(g) <= lca_cost(g, s)
                counts['multicopy_cost_checks'] += 1

    for genes, k, h in [([], 0, None), (['a'], -1, None), ([('x',)], 1, 1),
                        (['a'], 1, 0), (['a'], 0, 2)]:
        try:
            solve_incomplete(genes, k, h)
        except ValueError:
            continue
        raise AssertionError('invalid incomplete profile accepted')


def run():
    rng=Random(201103)
    counts=Counter()
    for n in range(1,6):
        xs=tuple(map(str,range(n)))
        ts=trees(xs)
        for g,s in product(ts,ts):
            assert dc(g,s)==lca_cost(g,s)
            assert (dc(g,s)==0)==(clades(g)==clades(s))
            counts['literal_pair_scores']+=1
        ps=list(combinations_with_replacement(ts,2))
        ps += [tuple(rng.choice(ts) for _ in range(rng.randint(1,5))) for _ in range(20)]
        for gs in ps:
            c,fs,q=factorize(gs)
            scores=[total(gs,s) for s in ts]
            opt=min(scores)
            result=solve(gs)
            assert result['score']==opt
            assert result['number_of_optima']==scores.count(opt)
            assert q<=opt
            assert sum(len(f['arms']) for f in fs)<=3*q
            counts['profile_optima']+=1
            # Every original optimum has all consensus clades, and every local
            # optimum tuple lifts; test all products when their count is small.
            for s,value in zip(ts,scores):
                if value==opt:assert c<=clades(s)
            locals=[trees(f['names']) for f in fs]
            if fs and len(fs)<=2:
                for choice in product(*locals):
                    s=lift(c,fs,choice)
                    v=sum(total(f['genes'],b) for f,b in zip(fs,choice))
                    assert total(gs,s)==v
                    counts['all_factor_lifts']+=1
            for k in sorted({0,q,max(0,opt-1),opt,opt+1,len(gs)-1,len(gs)}):
                out=kernel(gs,k)
                if out['kind']=='no': assert opt>k
                elif out['kind']=='yes':
                    assert opt<=k and total(gs,out['tree'])==out['score']<=k
                    if len(gs)>k:assert out['score']==opt
                else:
                    assert out['taxa']<=3*k and len(out['genes'])<=k
                    reduced_solution=solve(out['genes'])
                    assert reduced_solution['score']==opt
                    lifted=lift_kernel_solution(gs,reduced_solution['tree'])
                    assert total(gs,lifted)==opt
                    counts['reduced_solution_lifts']+=1
                counts['budget_branches']+=1
    for n in [6,7,8]:
        # Nested consensus blocks, repeated loci, and heterogeneous arities.
        for _ in range(45):
            a=trees(('a','b','c'))
            b=trees(('d','e','f'))
            gs=[]
            for j in range(rng.randint(2,5)):
                left=canonical(rng.choice(a),'g') if n>=7 else rng.choice(a)
                right=canonical(rng.choice(b),'h') if n>=8 else rng.choice(b)
                gs.append(canonical(left,right))
            c,fs,q=factorize(gs)
            for _ in range(8):
                choice=[rng.choice(trees(f['names'])) for f in fs]
                sp=lift(c,fs,choice)
                assert sum(lca_cost(g,sp) for g in gs)==sum(total(f['genes'],s) for f,s in zip(fs,choice))
                counts['nested_factor_lifts']+=1
            out=solve(gs)
            assert sum(lca_cost(g,out['tree']) for g in gs)==out['score']
            counts['nested_profiles']+=1
    # Sharpness: p disjoint unresolved tripods have q=OPT=p, 3p kernel taxa,
    # and exactly 2^p optimal species trees; the number of original taxa grows.
    for p in range(1,25):
        one=[];two=[]
        for j in range(p):
            a,b,c=(f'{j}{z}' for z in 'abc')
            one.append(canonical(canonical(a,b),c))
            two.append(canonical(canonical(a,c),b))
        gs=(graft(one),graft(two))
        out=solve(gs)
        assert out['deficit']==out['score']==p
        assert sum(out['factor_arities'])==3*p
        assert out['number_of_optima']==2**p
        if p>=2:
            ko=kernel(gs,p)
            assert ko['kind']=='kernel' and ko['taxa']==3*p
        counts['sharp_family']+=1
    bad=[{'genes': []},{'genes': [['a','a']]},{'genes': [['a','b'],['a','c']]},
         {'genes': [['a','b','c']]},{'genes': ['a'], 'budget': -1}]
    for case in bad:
        try:
            gs=profile(case['genes'])
            kernel(gs,case.get('budget',0))
        except ValueError:counts['invalid_inputs_rejected']+=1
        else:raise AssertionError('invalid input accepted')
    test_incomplete(rng, counts)
    print(json.dumps(dict(sorted(counts.items())),indent=2))

if __name__=='__main__':run()
