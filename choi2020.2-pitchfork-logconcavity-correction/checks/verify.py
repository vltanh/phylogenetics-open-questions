#!/usr/bin/env python3
"""Independent literal-graph checks of the source's six-leaf laws.
Graph pitchforks here use components after edge deletion, independently of
the local-neighbour pattern in Lean. No floating-point arithmetic is used.
"""
from fractions import Fraction as F
from collections import Counter,defaultdict
from pathlib import Path
from math import prod
import json

def edge(u,v): return tuple(sorted((u,v)))
def add_leaf(g,e,leaf,internal):
    return frozenset((g-{e})|{edge(e[0],internal),edge(e[1],internal),edge(leaf,internal)})
def degrees(g):
    d=Counter()
    for u,v in g: d[u]+=1;d[v]+=1
    return d

def component(g,start):
    seen={start};stack=[start]
    while stack:
        u=stack.pop()
        for a,b in g:
            if a==u and b not in seen:seen.add(b);stack.append(b)
            if b==u and a not in seen:seen.add(a);stack.append(a)
    return seen

def pitchforks(g,leaves):
    count=0
    for e in g:
        removed=g-{e}
        for endpoint in e:
            count += len(component(removed,endpoint)&leaves)==3
    return count

def local_pitchforks(g,leaves):
    vertices=set(sum((list(e) for e in g),[]))
    neighbors={u:{v for e in g if u in e for v in e if v!=u} for u in vertices}
    return sum(len(neighbors[u]&leaves)==2 and len(neighbors[v]&leaves)==1
        for u in vertices for v in neighbors[u])

def enumerate_histories(model):
    g=frozenset({edge(0,-1),edge(1,-1),edge(2,-1)})
    histories=[g]
    for new in range(3,6):
        out=[]
        for g in histories:
            d=degrees(g)
            options=[e for e in g if model=='PDA' or d[e[0]]==1 or d[e[1]]==1]
            for e in options: out.append(add_leaf(g,e,new,-new))
        histories=out
    return histories

def marginal_extension(model,limit=100):
    law={(2,2):F(4,5) if model=='YHK' else F(6,7),
         (0,3):F(1,5) if model=='YHK' else F(1,7)}
    failures=[]
    for n in range(6,limit+1):
        p=defaultdict(F)
        for (a,b),v in law.items(): p[a]+=v
        if any(p[k]**2 < p[k-1]*p[k+1] for k in range(1,max(p)+1)):
            failures.append(n)
        new=defaultdict(F)
        for (a,b),v in law.items():
            if model=='YHK':
                options=[(a,b,2*a),(a-1,b+1,a),(a+1,b,2*(b-a)),(a,b+1,n-a-2*b)]
                den=n
            else:
                options=[(a,b,n-3+3*a-b),(a-1,b+1,a),(a+1,b,3*(b-a)),(a,b+1,n-a-2*b)]
                den=2*n-3
            assert all(c>=0 for _,_,c in options)
            assert sum(c for _,_,c in options)==den
            for aa,bb,c in options:
                if c:new[aa,bb]+=v*c/den
        assert sum(new.values(),F(0))==1
        law=dict(new)
    return failures

def main():
    five=frozenset({edge(2,7),edge(0,6),edge(1,6),edge(3,8),edge(4,8),edge(6,7),edge(7,8)})
    ordered=[edge(2,7),edge(0,6),edge(1,6),edge(3,8),edge(4,8),edge(6,7),edge(7,8)]
    counts=[]
    for e in ordered:
        g=add_leaf(five,e,5,9)
        p=pitchforks(g,set(range(6)))
        assert p==local_pitchforks(g,set(range(6)))
        counts.append(p)
    assert counts==[0,2,2,2,2,2,2]
    result={'seven_edge_pitchfork_counts':counts,'literal_history_enumeration':{},
        'literature_status':'source-answered: Choi et al. 2020 equation (2)',
        'lean_status':'source-reviewed, compilation not run'}
    for model,total,zero in [('YHK',60,12),('PDA',105,15)]:
        hist=enumerate_histories(model)
        c=Counter(pitchforks(g,set(range(6))) for g in hist)
        assert len(hist)==total and c=={0:zero,2:total-zero}
        assert all(pitchforks(g,set(range(6)))==local_pitchforks(g,set(range(6))) for g in hist)
        assert all(len(g)==9 and len(component(g,0))==10 for g in hist)
        assert all(sorted(degrees(g).values())==[1]*6+[3]*4 for g in hist)
        result['literal_history_enumeration'][model]={'histories':len(hist),
            'counts':dict(sorted(c.items())),
            'law':{str(k):str(F(v,total)) for k,v in sorted(c.items())}}
    result['recurrence_check_only']={'max_n':100,'YHK_failure_n':marginal_extension('YHK'),
                                   'PDA_failure_n':marginal_extension('PDA'),
                                   'warning':'Does not prove the modified n>=7 conjecture.'}
    result['all_checks_passed']=True
    Path(__file__).with_name('verification.json').write_text(json.dumps(result,indent=2,sort_keys=True)+'\n')
    print(json.dumps(result,indent=2,sort_keys=True))

if __name__=='__main__':main()
