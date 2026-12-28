#!/usr/bin/env python3
"""Independent exhaustive word oracle, interval and pruning correctness checks."""
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import random, sys, json
HERE=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(HERE/'src'))
from online_mi import OnlineMI, LogExpression, mi_expr, upper_expr

rng=random.Random(20261130)
cases=0;box_checks=0;prefix_checks=0; words_checked=0; pruning=0; maximal_pruning=0

def test(profiles,k,epsilon,K,vertex_limit=6):
    global cases, box_checks,prefix_checks,words_checked,pruning
    o=OnlineMI(profiles,k,epsilon,vertex_limit)
    br=o.brute_top(K);got,stats=o.top(K)
    assert [x[0] for x in got]==[x[0] for x in br],(profiles,k,epsilon,K,got,br)
    assert stats.visited <= sum(o.sigma**j for j in range(k+1))
    pruning+=stats.pruned
    stream, streamstats=o.stream_top(K)
    assert [w for w,v in stream]==[w for w,v in br]
    if K>0:
        full=o.brute()
        budget=max(1, K//2)
        expected=[];spent=0
        for word,mi in full:
            cost=sum(v>o.epsilon for v in o.word_scores(word))
            if spent+cost>budget:break
            spent+=cost;expected.append(word)
        got_budget,got_spent,_=o.tuple_budget_prefix(budget)
        assert got_spent==spent and [w for w,_ in got_budget]==expected
    for d in range(k+1):
        for pre in product(range(o.sigma), repeat=d):
            lo,hi=o.bounds(pre); ub=upper_expr(lo,hi,vertex_limit)
            prefix_checks+=1
            for tail in product(range(o.sigma), repeat=k-d):
                w=pre+tail;s=o.word_scores(w)
                assert all(lo[i]<=s[i]<=hi[i] for i in range(o.B))
                assert ub.cmp(mi_expr(s))>=0, (lo,hi,ub,mi_expr(s))
                words_checked+=1
            # Verify exact max-over-vertices for small branch counts by brute box corners
            if o.B<=6:
                for bits in product((0,1),repeat=o.B):
                    v=[hi[i] if bits[i] else lo[i] for i in range(o.B)]
                    assert ub.cmp(mi_expr(v))>=0
                    box_checks+=1
    cases+=1

for trial in range(90):
    sigma=rng.choice((2,2,3))
    B=rng.choice((2,3,4))
    m=rng.randrange(1,5)
    k=rng.randrange(1,m+1)
    ghosts=rng.choice((1,1,2))
    def col():
        v=[rng.randrange(5) for _ in range(sigma)]
        if sum(v)==0:v[0]=1
        return [Q(x,sum(v)) for x in v]
    P=[[[col() for _ in range(m)] for _ in range(ghosts)] for _ in range(B)]
    eps=rng.choice((Q(0),Q(1,32),Q(1,8),Q(1,2)))
    K=rng.randint(0, min(sigma**k,8))
    test(P,k,eps,K,vertex_limit=rng.choice((1,2,6)))

# All-zero/tied scores: lexical stability and valid pruning on equality.
P=[[[[Q(1,2),Q(1,2)] for _ in range(6)]] for _ in range(4)]
for K in (1,2,5,12):test(P,6,0,K)

# Every score exists: no threshold-assisted reduction. Exact MI envelope prunes.
sigma=4; k=7
P=[]
for b in range(4):
    c=[Q(1,8) if a!=b else Q(5,8) for a in range(4)]
    P.append([[c[:] for _ in range(k)]])
engine=OnlineMI(P,k,Q(0),vertex_limit=4)
best,stats=engine.top(12)
assert [w for w,_ in best] == [w for w,_ in engine.brute_top(12)]
assert stats.completed<4**k//4,(stats.completed,4**k)
maximal_pruning=4**k-stats.completed

# All positive scores; group-branch upper bound for large branch count.
P=[]
for i in range(9):
    c=[Q(1,2),Q(1,2)] if i%3==0 else [Q(3,4),Q(1,4)]
    P.append([[c]*3])
test(P,3,0,4,vertex_limit=4)

report={'random_instances':90, 'additional_examples':6, 'prefix_interval_checks':prefix_checks,
        'full_word_cover_checks':words_checked,'box_vertex_checks':box_checks,
        'pruned_prefixes':pruning,'positive_full_universe':4**k,
        'positive_instance_completed_leaves':stats.completed,
        'positive_instance_pruned_words':maximal_pruning,'verified':'exhaustive oracle with exact rational logarithm comparisons'}
(HERE/'checks/results.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
