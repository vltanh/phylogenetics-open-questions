#!/usr/bin/env python3
"""Independent exact checks. Standard library only; does not invoke Lean.

Input trees are independently enumerated by canonical bipartitions. Candidate
character scores use set-valued Fitch recursion. This does not use the Lean
moment or composition recurrences to obtain the observed tree/character data.
"""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import comb, factorial
import json
from pathlib import Path

@lru_cache(None)
def odd(k):
    return 1 if k == 0 else (2*k-1)*odd(k-1)

@lru_cache(None)
def binary_trees(mask):
    if mask & (mask-1) == 0:
        return (mask.bit_length()-1,)
    anchor = mask & -mask
    result = []
    left = (mask-1) & mask
    while left:
        right = mask ^ left
        if right and left & anchor:
            result.extend((a,b) for a in binary_trees(left) for b in binary_trees(right))
        left = (left-1) & mask
    return tuple(result)

def clusters(tree):
    if isinstance(tree,int):
        return 1 << tree, []
    a, aa = clusters(tree[0]); b, bb = clusters(tree[1])
    return a | b, aa + bb + [a | b]

def fitch(tree, character):
    if isinstance(tree,int):
        return frozenset({(character >> tree) & 1}), 0
    a,x = fitch(tree[0],character); b,y = fitch(tree[1],character)
    intersection = a & b
    return (intersection,x+y) if intersection else (a | b,x+y+1)

def cat(labels):
    tree = labels[0]
    for taxon in labels[1:]: tree = (tree,taxon)
    return tree

def candidates(h):
    a = cat(list(range(h))); d = cat(list(range(h,2*h)))
    x,y = 2*h,2*h+1
    return ((a,x),(y,d)),((a,d),(x,y))

@lru_cache(None)
def composition_count(total,parts):
    if parts == 0: return int(total == 0)
    return sum(odd(first)*composition_count(total-first,parts-1)
               for first in range(1,total-parts+2))

def positive_moment(k):
    return Fraction((2*k+3)*odd(k+1)**2,2**(2*k+2)*factorial(2*k+4))

def uniform_closed(n,h):
    ratio = Fraction(2**(n-2)*factorial(n-2),odd(n-2))
    r = h//2
    return ratio/2*sum((positive_moment(i+j) for i in range(r) for j in range(r)),Fraction())

def exact_uniform_gap(h):
    n=2*h+2; truth, alternative=candidates(h)
    total=Fraction()
    for mask in range(1,(1 << (n-1))-1):
        k=mask.bit_count()
        if 2 <= k <= n-2:
            gap=fitch(truth,mask)[1]-fitch(alternative,mask)[1]
            assert -1 <= gap <= 1
            total += Fraction(odd(k-1)*odd(n-k-1),odd(n-2))*gap
    return total

def check_fitch_masses(h):
    tree=cat(list(range(h))); counts=Counter()
    for mask in range(1<<h):
        state,_=fitch(tree,mask)
        counts[(tuple(sorted(state)),mask.bit_count())]+=1
    # Independent generating recursion, with integer coefficients.
    masses={((0,),0):1}
    if h:
        masses={((0,),0):1,((1,),1):1}
    for size in range(1,h):
        nxt=Counter()
        for (state,k),value in masses.items():
            for leaf in (0,1):
                a=set(state);b={leaf};merged=a&b or a|b
                nxt[(tuple(sorted(merged)),k+leaf)]+=value
        masses=nxt
    assert counts==masses


def main():
    report={"lean_compiled":False,"arithmetic":"exact integer/rational",
            "uniform_character_checks":[],"rf_tree_enumeration":[]}
    for h in range(1,11): check_fitch_masses(h)
    for h in (2,3,4,5,6,8):
        n=2*h+2
        direct=exact_uniform_gap(h);closed=uniform_closed(n,h)
        assert direct==closed,(n,direct,closed)
        lower=Fraction(2**(n-2)*factorial(n-2),64*odd(n-2))
        assert direct>=lower>0
        report["uniform_character_checks"].append({"n":n,"gap":str(direct),"lower":str(lower)})
    for n in range(4,9):
        mask=(1 << (n-1))-1
        trees=binary_trees(mask)
        assert len(trees)==odd(n-2)
        true_rooted=cat(list(range(n-1)))
        true_splits=set(clusters(true_rooted)[1][:-1])
        hist=Counter()
        split_counts=Counter()
        for t in trees:
            splits=set(clusters(t)[1][:-1])
            assert len(splits)==n-3
            hist[len(splits & true_splits)]+=1
            split_counts.update(splits)
        for split,count in split_counts.items():
            k=split.bit_count()
            assert count==odd(k-1)*odd(n-k-1)
        # The binomial moments of common-split counts must equal all
        # composition-refinement sums, not just match at selected q values.
        for r in range(n-2):
            observed=sum(count*comb(common,r) for common,count in hist.items() if common>=r)
            expected=composition_count(n-2,r+1)
            assert observed==expected,(n,r,observed,expected)
        report["rf_tree_enumeration"].append({"n":n,"trees":len(trees),
            "common_split_histogram":dict(sorted(hist.items()))})
    # Finite audit of the general recurrence/inequality used in the proof.
    for m in range(101):
        convolution=sum(odd(i+1)*odd(m+1-i) for i in range(m+1))
        assert convolution<=3*odd(m+1)
        if m:
            prev=sum(odd(i+1)*odd(m-i) for i in range(m))
            assert convolution==odd(m+1)+(m+2)*prev
        ratio=Fraction(2**m*factorial(m),odd(m))
        assert ratio**2>=3*m+1
    # Original six-taxon shape direction, obtained from every input tree.
    truth,alt=candidates(2);st=sa=0
    for t in binary_trees(31):
        splits=clusters(t)[1][:-1]
        st+=sum(fitch(truth,s)[1] for s in splits)
        sa+=sum(fitch(alt,s)[1] for s in splits)
    assert (st,sa)==(627,621)
    report["six_taxon_uniform_totals"]={"caterpillar":st,"three_cherry":sa,"inputs":105}
    report["status"]="passed"
    path=Path(__file__).with_name("verification.json")
    path.write_text(json.dumps(report,indent=2)+"\n")
    print(json.dumps(report,indent=2))

if __name__=="__main__":main()
