#!/usr/bin/env python3
"""Independent exact checks: coalescent histories, rooted-tree weights, count
convolution versus cubic compression, and direct full-data variance."""
from itertools import combinations,product,permutations
from fractions import Fraction as F
from math import comb
from collections import Counter
from history_tables import table
from finite_loci import *
from asymptotic import certificates

EXPECTED={0:[F(1,9)]*9,1:[F(1,9)]*9,
          2:[F(x,225) for x in (37,19,19,19,28,28,19,28,28)],
          3:[F(x,15) for x in (3,1,1,1,3,1,1,1,3)]}
for overlap in range(4):
    r=tuple(range(overlap))+tuple(range(4,8-overlap))
    probs,counts,total,_=table((0,1,2,3),r)
    assert list(probs)==EXPECTED[overlap]
print('PASS: all four exact ranked-history pair tables')

# Independent algorithm: enumerate rooted trees, then weight by the number of
# linear extensions of their child-before-parent merger orders.
import tree_weights

checks=0;permutation_checks=0
for m in range(9):
    for method in ['pearson','g']:
        rule=outlier_rule(m,method)
        for a in range(m+1):
            for b in range(m-a+1):
                c=m-a-b
                for u in permutations((a,b,c)):
                    assert rule((a,b,c))==rule(u);permutation_checks+=1
        for weights,denom,compressed in [(J2,D2,compressed_pair2),(J3,D3,compressed_pair3)]:
            expected=pair_tail(m,rule,weights,denom)[0]
            assert compressed(m,rule)[0]==expected
            checks+=1
print(f'PASS: {checks} cubic/full-count comparisons; {permutation_checks} rule-permutation checks')

# Three-locus exact values agreed by both published rules.
for method in ['pearson','g']:
    d=baseline(5,3,method)
    assert d['outlier_probability']==F(1,9)
    assert d['joint_overlap2']==F(18433,1265625)
    assert d['joint_overlap3']==F(29,1125)
    assert d['variance']==F(24704,7695)
    assert d['second_moment']==F(1027,285)

# Entire five-taxon experiment, independently of pair-table aggregation.
# Each labelled unrooted quintet (two cherries plus a singleton) is uniform.
taxa=set(range(5));quartets=list(combinations(range(5),4));gene_vectors=[]
for single in range(5):
    others=sorted(taxa-{single});anchor=others[0]
    for partner in others[1:]:
        a,b=anchor,partner;c,d=sorted(set(others)-{a,b})
        tree=((a,b),(single,(c,d)))
        gene_vectors.append(tuple(tree_weights.outcome(tree,q) for q in quartets))
assert len(set(gene_vectors))==15
full_datasets=0
for m in range(1,4):
    for method in ['pearson','g']:
        rule=outlier_rule(m,method);sum_s=sum_sq=0
        for genes in product(gene_vectors,repeat=m):
            s=0
            for q in range(5):
                cs=tuple(sum(g[q]==i for g in genes) for i in range(3))
                s+=rule(cs)
            sum_s+=s;sum_sq+=s*s;full_datasets+=1
        ES=F(sum_s,15**m);ES2=F(sum_sq,15**m);alpha=F(1,20)
        var=(ES2-ES*ES)/(5*alpha*(1-alpha))
        sec=(ES2-10*alpha*ES+25*alpha*alpha)/(5*alpha*(1-alpha))
        got=baseline(5,m,method)
        assert var==got['variance'] and sec==got['second_moment']
print(f'PASS: direct whole-gene-tree variance on {full_datasets} complete datasets')

cert=certificates()
for item in ('corrected_overlap2','corrected_overlap3','corrected_n23'):
    assert cert[item]['width_upper']<=2e-18
print('PASS: exact-rational Gaussian-series enclosures (analytic bridge is paper-only)')
