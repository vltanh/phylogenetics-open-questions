#!/usr/bin/env python3
"""Independent exact checks; these are not Lean compilation or extraction."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import factorial
from pathlib import Path
import json

import clock_search as c


def all_trees(n):
    trees = (0,)
    for label in range(1,n):
        following = tuple(t for parent in trees for t in c.insert_taxon(parent,label))
        assert len(set(following)) == len(following)
        for tree in following:
            assert c.restrict(tree,set(range(label))) in trees
        trees=following
    return trees


def direct_probability(tree,ranking,z,pattern,q):
    """Enumerate every hidden internal state, independent of recursive pruning."""
    masks=c.internal_clades(tree)
    rank={mask:i+1 for i,mask in enumerate(ranking)}
    edges=[]
    def walk(node):
        if isinstance(node,int):
            return
        parent=c.clade(node)
        for child in node:
            child_mask=c.clade(child)
            child_rank=0 if isinstance(child,int) else rank[child_mask]
            theta=c.fprod(z[child_rank:rank[parent]])
            edges.append((parent,child,theta))
            walk(child)
    walk(tree)
    answer=F(0)
    for values in product(range(q),repeat=len(masks)):
        assignment=dict(zip(masks,values))
        value=F(1,q)
        for parent,child,theta in edges:
            a=assignment[parent]
            b=pattern[child] if isinstance(child,int) else assignment[c.clade(child)]
            value*=theta*int(a==b)+(1-theta)/q
        answer+=value
    return answer


def restrict_chart(tree,ranking,z,k):
    old_rank={mask:i+1 for i,mask in enumerate(ranking)}
    surviving={}
    def walk(node):
        if isinstance(node,int):
            return node if node<k else None
        a,b=map(walk,node)
        if a is None:return b
        if b is None:return a
        result=c.canonical((a,b))
        surviving[c.clade(result)]=old_rank[c.clade(node)]
        return result
    prefix=walk(tree)
    order=tuple(sorted(surviving,key=surviving.get))
    new_z=[];previous=0
    for mask in order:
        current=surviving[mask]
        new_z.append(c.fprod(z[previous:current]))
        previous=current
    return prefix,order,tuple(new_z)


def run():
    counts=Counter()
    tree_counts={}
    for n in range(2,7):
        trees=all_trees(n)
        expected=1
        for k in range(2,n):expected*=2*k-1
        assert len(trees)==expected
        ranking_count=0
        for tree in trees:
            orders=tuple(c.rankings(tree))
            assert len(set(orders))==len(orders)
            for order in orders:
                c.validate_ranking(tree,order)
                ranking_count+=1
        assert ranking_count==factorial(n)*factorial(n-1)//2**(n-1)
        tree_counts[n]={"topologies":len(trees),"rankings":ranking_count}
        counts['topologies']+=len(trees)
        counts['rankings']+=ranking_count

    for q in [2,4]:
        for n in [2,3,4]:
            for tree in all_trees(n)[:2]:
                order=next(c.rankings(tree))
                z=tuple(F(i+2,i+3) for i in range(n-1))
                mass=F(0)
                for pattern in product(range(q),repeat=n):
                    p=c.point_probability(tree,order,z,pattern,q)
                    assert 0<p<=F(1,q)
                    mass+=p
                    if n<=3 or counts['site_probability_evaluations']%13==0:
                        assert p==direct_probability(tree,order,z,pattern,q)
                        counts['hidden_state_direct']+=1
                    counts['site_probability_evaluations']+=1
                assert mass==1
                counts['normalized_models']+=1

    for q in [2,4]:
        for tree in all_trees(4)[:3]:
            order=next(c.rankings(tree))
            for lo,hi in [((F(0),)*3,(F(1),)*3),
                          ((F(1,4),F(1,2),F(0)),(F(3,4),F(3,4),F(1,2)))]:
                pattern_list=list(product(range(q),repeat=4))[::max(1,q**4//16)]
                for pattern in pattern_list:
                    low,upper=c.interval_probability(tree,order,lo,hi,pattern,q)
                    for z in product(*[(a,(a+b)/2,b) for a,b in zip(lo,hi)]):
                        actual=c.point_probability(tree,order,z,pattern,q)
                        assert low<=actual<=upper
                        counts['interval_inclusions']+=1
                data={pattern_list[0]:2,pattern_list[-1]:1}
                for a,b in [(lo,hi),(lo,tuple((x+y)/2 for x,y in zip(lo,hi)))]:
                    pa=c.point_likelihood(tree,order,a,data,q)
                    pb=c.point_likelihood(tree,order,b,data,q)
                    delta=max(abs(x-y) for x,y in zip(a,b))
                    assert abs(pa-pb)<=3*7*3*delta
                    counts['likelihood_lipschitz']+=1
                for corner in product([F(0),F(1)],repeat=3):
                    delta=F(1,16)
                    interior=tuple((1-2*delta)*x+delta for x in corner)
                    assert all(0<x<1 for x in interior)
                    assert abs(c.point_likelihood(tree,order,corner,data,q)-
                               c.point_likelihood(tree,order,interior,data,q))<=3*7*3*delta
                    counts['boundary_approximations']+=1

    for tree in all_trees(5)[::26]:
        order=next(c.rankings(tree));z=(F(2,3),F(3,4),F(4,5),F(5,6))
        full={p:c.point_probability(tree,order,z,p,2) for p in product(range(2),repeat=5)}
        for k in [2,3,4]:
            prefix,rank,parameters=restrict_chart(tree,order,z,k)
            marginal=Counter()
            for p,value in full.items():marginal[p[:k]]+=value
            for p,value in marginal.items():
                assert c.point_probability(prefix,rank,parameters,p,2)==value
                counts['projected_model_identities']+=1
            assert all(value<=marginal[p[:k]] for p,value in full.items())
            data={p:1 for p in full}
            prefix_data=Counter()
            for p,count in data.items():prefix_data[p[:k]]+=count
            actual=c.point_likelihood(prefix,rank,parameters,prefix_data,2)
            assert actual<=c.prefix_bound(prefix,data,k,2)
            counts['prefix_cherry_bounds']+=1

    examples={}
    for q,denom in [(2,32),(4,64)]:
        result=c.search({(0,0,0):1},3,q,F(1,denom))
        assert result['epsilon_certificate_complete']
        assert F(result['upper'])==F(1,q)
        assert F(result['gap'])<=F(1,denom)
        inc=result['incumbent'];theta=tuple(map(F,inc['increments']))
        assert all(0<x<1 for x in theta)
        assert c.point_likelihood(c.tree_tuple(inc['tree']),tuple(inc['ranking']),theta,
                                 {(0,0,0):1},q)==F(result['lower'])
        assert result['statistics']['split_boxes']>0
        examples['boundary_CFN' if q==2 else 'boundary_JC']=result

    seed={'tree':[[0,1],[2,[3,4]]],'ranking':[24,3,28,31],
          'increments':['999/1000','1','998/999','5/499']}
    data={(0,0,0,0,0):4,(0,0,1,1,1):4}
    result=c.search(data,5,2,seed=seed,relative_epsilon=F(1,20))
    assert result['epsilon_certificate_complete']
    assert F(result['upper_lower_ratio'])<=F(21,20)
    short=[row for row in result['pruned_prefix_certificates'] if row['taxa']==3]
    assert len(short)==2
    eliminated=set()
    for row in short:
        prefix=c.tree_tuple(row['tree'])
        completions=[t for t in all_trees(5) if c.restrict(t,set(range(3)))==prefix]
        assert len(completions)==35
        eliminated.update(completions)
        assert F(row['upper'])<F(row['incumbent'])
    assert len(eliminated)==70
    examples['completion_pruning']=result
    counts['certified_three_taxon_prefixes']=2
    counts['five_taxon_completions_eliminated']=70
    counts['complete_search_examples']=3

    partial=c.search({(0,0,0):1},3,2,F(1,1000),budget=0)
    assert partial['status']=='Partial' and not partial['epsilon_certificate_complete']
    assert F(partial['lower'])<=F(1,2)<=F(partial['upper'])
    for invalid in [{'taxa':True,'patterns':[]},{'taxa':3,'model':'HKY','patterns':[]},
                    {'taxa':3,'patterns':[{'states':[0,False,0],'count':1}]}]:
        try:c.parse(invalid)
        except ValueError:counts['input_rejections']+=1
        else:raise AssertionError('Invalid input accepted')
    Path('checks/example_results.json').write_text(json.dumps(examples,indent=2)+'\n')
    report={'status':'passed','counts':dict(counts),'enumeration':tree_counts,
            'compiles_Lean_in_this_check':False,'all_arithmetic':'exact Python Fraction; integer combinatorics'}
    Path('checks/check_results.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report,indent=2))


if __name__=='__main__':run()
