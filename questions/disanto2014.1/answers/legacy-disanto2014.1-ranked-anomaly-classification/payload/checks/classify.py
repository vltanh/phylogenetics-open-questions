#!/usr/bin/env python3
"""Quadratic cut classifier for ranked-MSC anomaly admission.

Merger clades are positive integer bitmasks, ordered youngest first.
Example: python classify.py --taxa 6 --mergers 3,12,28,35,63
"""
from fractions import Fraction as F
from math import comb, prod
import argparse, json

def validate(n, mergers):
    if n < 2 or len(mergers) != n-1:
        raise ValueError('Need n >= 2 and exactly n-1 mergers')
    current = {1 << i for i in range(n)}
    children = []
    for c in mergers:
        pair = [a for a in current if a & c == a]
        if len(pair) != 2 or pair[0] | pair[1] != c:
            raise ValueError(f'Invalid merger clade {c}')
        children.append(tuple(pair));current.difference_update(pair);current.add(c)
    if current != {(1 << n)-1}:
        raise ValueError('Final merger is not the full taxon set')
    return children

def cut_scan(n, mergers):
    """O(n^2) population-pointer/count updates; O(n) working storage."""
    children = validate(n,mergers)
    current = {1 << i for i in range(n)}
    ancestors = []
    sizes = {c:c.bit_count() for c in current.union(mergers)}
    for e,c in enumerate(mergers[:-1],1):
        pair=children[e-1]
        current.difference_update(pair);current.add(c)
        ancestors=[c if a in pair else a for a in ancestors]+[c]
        counts={p:sizes[p] for p in current}
        word=[]
        for p in ancestors:
            word.append(counts[p]-1);counts[p]-=1
        yield e,tuple(word),tuple(sorted(current))

def race_probability(word):
    q=sum(word);answer=F(1)
    for d in word:
        assert q>0 and d>0
        answer/=q;q-=d
    assert q==0
    return answer

def root_weight(m):
    return F(1,prod(comb(k,2) for k in range(2,m+1)))

def classify(n,mergers,all_cuts=False):
    mergers=tuple(mergers)
    record={'taxa':n,'mergers':list(mergers),'anomaly_admitting':False}
    cuts=[]
    for e,w,pops in cut_scan(n,mergers):
        cuts.append({'cut':e,'populations':pops,'decrements':w})
        for j,(a,b) in enumerate(zip(w,w[1:])):
            if a < b:
                # The two events lie in distinct populations, of sizes >=2 and >=3.
                assert n >= 5
                rival=list(mergers);rival[j],rival[j+1]=rival[j+1],rival[j]
                validate(n,rival)
                other=list(w);other[j],other[j+1]=other[j+1],other[j]
                own=root_weight(n-e)*race_probability(w)
                alt=root_weight(n-e)*race_probability(other)
                delta=alt-own
                assert delta>0
                eps=delta/(16*comb(n,2)*(n-3))
                x=[1-eps]*(n-2);x[e-1]=(delta/(8*e))**e
                record.update(anomaly_admitting=True,bad_cut=e,
                    swapped_ranks=[j+1,j+2],rival_mergers=rival,
                    populations=pops,decrements=w,
                    boundary_own=str(own),boundary_rival=str(alt),
                    boundary_gap=str(delta),survival_parameters=list(map(str,x)),
                    guaranteed_probability_gap=str(delta/2))
                if all_cuts:record['cuts']=cuts
                return record
    if all_cuts:record['cuts']=cuts
    return record

if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--taxa',type=int,required=True)
    ap.add_argument('--mergers',required=True,help='comma-separated clade masks, youngest first')
    ap.add_argument('--all-cuts',action='store_true')
    args=ap.parse_args()
    print(json.dumps(classify(args.taxa,[int(x) for x in args.mergers.split(',')],args.all_cuts),indent=2))
