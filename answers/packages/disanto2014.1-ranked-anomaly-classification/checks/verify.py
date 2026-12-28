#!/usr/bin/env python3
"""Independent literal-clade checks of the cut classifier and its witnesses."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from math import comb
from pathlib import Path
import json
from coalescent import rankings,lineages,polynomial,evaluate,add
from classify import cut_scan,classify,race_probability

def literal_words(s,n):
    ss=lineages(s,n);result=[]
    for e in range(1,n-1):
        pops=ss[e];word=[]
        for j,c in enumerate(s[:e]):
            p=next(p for p in pops if c&p==c)
            # Direct count of blocks of the actual matching gene partition.
            count=sum(a&p==a for a in ss[j])
            word.append(count-1)
        result.append(tuple(word))
    return result

def local_mp(s,n):
    ls=lineages(s,n)
    for j,c in enumerate(s):
        children=[a for a in ls[j] if a&c==a]
        count={p:p.bit_count() for p in children};word=[]
        for d in s[:j]:
            if d&c==d:
                p=next(p for p in children if p&d==d)
                word.append(count[p]-1);count[p]-=1
        if any(a<b for a,b in zip(word,word[1:])):return False
    return True

def ranked_shape(s,n):
    current={1<<i:() for i in range(n)}
    for j,c in enumerate(s):
        children=[a for a in current if a&c==a]
        a,b=sorted((current.pop(x) for x in children))
        current[c]=(j,a,b)
    return next(iter(current.values()))

def main():
    counts={};new_counts={};boundary_checks=0;prefix_checks=0
    for n in range(2,8):
        rs=rankings(n);groups={}
        for s in rs:
            key=ranked_shape(s,n)
            if key not in groups:groups[key]=[s,0]
            groups[key][1]+=1
        bad=mpbad=0
        for s,multiplicity in groups.values():
            direct=literal_words(s,n)
            assert direct==[w for _,w,_ in cut_scan(n,s)]
            r=classify(n,s);bad+=multiplicity*r['anomaly_admitting']
            if r['anomaly_admitting']:
                mpbad+=multiplicity*local_mp(s,n)
                g=tuple(r['rival_mergers']);e=r['bad_cut']
                v=[F(1)]*(n-2);v[e-1]=F(0)
                p,q=polynomial(s,s,n),polynomial(s,g,n)
                assert evaluate(p,v)==F(r['boundary_own'])
                assert evaluate(q,v)==F(r['boundary_rival'])
                x=list(map(F,r['survival_parameters']))
                assert all(0<a<1 for a in x)
                assert evaluate(q,x)-evaluate(p,x)>=F(r['guaranteed_probability_gap'])>0
                boundary_checks+=1
            else:
                # Exhaustive integer count vectors for every actual population cut.
                for e,word,pops in cut_scan(n,s):
                    caps=[p.bit_count() for p in pops]
                    initial=sum(comb(c,2) for c in caps)
                    for consumed in product(*(range(c) for c in caps)):
                        k=sum(consumed)
                        other=sum(comb(c-d,2) for c,d in zip(caps,consumed))
                        own=initial-sum(word[:k])
                        assert own<=other
                        prefix_checks+=1
        counts[n]=bad;new_counts[n]=mpbad
    assert counts=={2:0,3:0,4:0,5:30,6:1080,7:35910}
    assert new_counts=={2:0,3:0,4:0,5:0,6:180,7:5670}
    s=(3,12,28,35,63);g=(12,3,28,35,63)
    assert local_mp(s,6)
    x=(F(999,1000),F(999,1000),F(1,100),F(999,1000))
    gap=evaluate(polynomial(s,g,6),x)-evaluate(polynomial(s,s,6),x)
    assert gap==F(106899598332035967659770327667,8000000000000000000000000000000)
    # Full exact normalization of the six-taxon species model at the witness.
    total=sum(evaluate(polynomial(s,h,6),x) for h in rankings(6))
    assert total==1
    report={'anomaly_admitting_labeled_rankings':counts,'beyond_nmp_subtrees':new_counts,
            'distinct_shape_boundary_and_positive_witness_checks':boundary_checks,
            'admissible_prefix_rate_checks':prefix_checks,'normalized_six_taxon_histories':2700,
            'six_taxon_gap':str(gap),'lean_compiled':False}
    print(json.dumps(report,indent=2))
    Path(__file__).with_name('results.json').write_text(json.dumps(report,indent=2)+'\n')

if __name__=='__main__':main()
