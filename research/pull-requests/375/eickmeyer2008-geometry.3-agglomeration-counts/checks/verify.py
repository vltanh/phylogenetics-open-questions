#!/usr/bin/env python3
"""Exact comparison with a separate literal full-tree cherry enumerator."""
from pathlib import Path
import sys
from fractions import Fraction
from itertools import combinations, permutations
import random
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'src'))
from count_cones import adjacency, internal_skeleton, cone_counts, sample_history, sample_cone, cherry_history
from nj_independent import trees, literal_histories, hook

checked=0
for n in range(3,9):
    total=0
    for es in trees(n):
        graph=adjacency(es); core=internal_skeleton(graph)
        result=cone_counts(core)
        expected=literal_histories(es)
        assert result['raw_histories']==expected==hook(es)
        assert result['cones']==(expected if n==3 else expected//2)
        total+=result['cones'];checked+=1
    print('taxa',n,'trees',len(trees(n)),'total_cones',total,flush=True)
print('PASS:',checked,'literal-tree/implementation comparisons')

# Exact probability calculation for every binary shuffle word through length 9.
words=0
for n in range(10):
    for a in range(n+1):
        probabilities=[]
        for positions in combinations(range(n),a):
            selected=set(positions); rem=[a,n-a]; p=Fraction(1)
            for j in range(n):
                i=0 if j in selected else 1
                p*=Fraction(rem[i],sum(rem));rem[i]-=1
            probabilities.append(p);words+=1
        assert len(set(probabilities))==1
        assert sum(probabilities)==1
print('PASS:',words,'exact shuffle probabilities')

# Verify the final-pair quotient against independently enumerated literal histories.
quotients=0
for n in range(4,7):
    for es in trees(n):
        graph=adjacency(es); core=internal_skeleton(graph)
        fibres={}
        for h in permutations(core):
            try: cherry_history(graph,h)
            except ValueError: continue
            key=(h[:-2],tuple(sorted(h[-2:],key=repr)))
            fibres[key]=fibres.get(key,0)+1
        assert all(v==2 for v in fibres.values())
        assert len(fibres)==cone_counts(core)['cones']
        quotients+=len(fibres)
print('PASS:',quotients,'literal final-pair fibres, all of size two')

# Input-validation and reproducible canonical samples.
for es in trees(7)[::13]:
    graph=adjacency(es);core=internal_skeleton(graph)
    for seed in (0,1,2026):
        sample=sample_cone(core,seed)
        assert sample['terminal_edge']==sorted(sample['terminal_edge'],key=repr)
        assert sample==sample_cone(core,seed)
for edges in [[(0,0)],[(0,1),(0,1)],[(0,1),(1,2)],[(0,1),(0,2),(0,3),(0,4)]]:
    try: adjacency(edges)
    except ValueError: pass
    else: raise AssertionError('Invalid input accepted')
print('PASS: validation and canonical reproducible samples')
