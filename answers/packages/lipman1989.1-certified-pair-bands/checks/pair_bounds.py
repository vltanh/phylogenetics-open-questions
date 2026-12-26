"""Certified scalar bounds and cell masks for unit-cost sum-of-pairs alignment.

Run 'python3 pair_bounds.py 0 1 01 010 --pair 0 3 --budget 9'. A budget
obtained from any feasible multiple alignment makes the mask safe for every
optimal alignment. Bounds returned by the packing solver use exact fractions.
"""
import argparse
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product

def packing(edges, clusters, gains):
    """Maximize excess captured without using a pair more than once."""
    # The zero packing and slack variables form an initial feasible basis.
    m, n = len(edges), len(clusters)
    rows = [[Fraction(e in h) for h in clusters] + [Fraction(i==j) for j in range(m)] + [Fraction(1)]
            for i,e in enumerate(edges)]
    cost = [-Fraction(g) for g in gains] + [Fraction(0)]*(m+1)
    basic = list(range(n,n+m))
    while True:
        col = next((j for j,v in enumerate(cost[:-1]) if v<0),None)
        if col is None:
            break
        eligible = [i for i,row in enumerate(rows) if row[col]>0]
        leave = min(eligible,key=lambda i:(rows[i][-1]/rows[i][col],basic[i]))
        coeff = rows[leave][col]
        rows[leave] = [v/coeff for v in rows[leave]]
        pivot = rows[leave]
        for i,row in enumerate(rows):
            if i!=leave and row[col]:
                rows[i] = [a-row[col]*b for a,b in zip(row,pivot)]
        cost = [a-cost[col]*b for a,b in zip(cost,pivot)]
        basic[leave] = col
    x = [Fraction(0)]*n
    for i,j in enumerate(basic):
        if j<n:
            x[j]=rows[i][-1]
    y=cost[n:n+m]
    # Check primal and dual feasibility and equality on the returned solution.
    assert all(v>=0 for v in x+y)
    assert all(sum(v for v,h in zip(x,clusters) if e in h)<=1 for e in edges)
    assert all(sum(v for v,e in zip(y,edges) if e in h)>=g for g,h in zip(gains,clusters))
    assert sum(a*b for a,b in zip(x,gains))==cost[-1]==sum(y)
    return cost[-1]

@lru_cache(None)
def distances(words):
    """Shortest prefixes on the alignment lattice, for two or three strings in normal use."""
    n=len(words)
    steps=[s for s in product((0,1),repeat=n) if any(s)]
    pairs=list(combinations(range(n),2))
    end=tuple(map(len,words))
    dist={}
    for state in product(*(range(v+1) for v in end)):
        if not any(state):
            dist[state]=0
            continue
        choices=[]
        for step in steps:
            if any(a>b for a,b in zip(step,state)):
                continue
            prev=tuple(b-a for a,b in zip(step,state))
            col=[w[i] if use else None for w,i,use in zip(words,prev,step)]
            choices.append(dist[prev]+sum(col[i]!=col[j] for i,j in pairs))
        dist[state]=min(choices)
    return dist

def optimum(words):
    return distances(words)[tuple(map(len,words))]

def profile(words,i,j):
    fwd=distances(words)
    back=distances(tuple(w[::-1] for w in words))
    end=tuple(map(len,words))
    result={}
    for v,d in fwd.items():
        cell=v[i],v[j]
        cost=d+back[tuple(n-k for n,k in zip(end,v))]
        result[cell]=min(result.get(cell,cost),cost)
    return result

def bounds(words,pair,budget):
    words=tuple(words)
    pairs=list(combinations(range(len(words)),2))
    if pair not in pairs:
        raise ValueError('The distinguished pair must satisfy 0 <= i < j < number of strings.')
    triples=list(combinations(range(len(words)),3))
    sub=lambda h:tuple(words[i] for i in h)
    p={e:optimum(sub(e)) for e in pairs}
    t={h:optimum(sub(h)) for h in triples}
    spokes={h:frozenset(combinations(h,2)) for h in triples}
    other=[h for h in triples if pair not in spokes[h]]
    residual=packing([e for e in pairs if e!=pair],[spokes[h] for h in other],
                     [t[h]-sum(p[e] for e in spokes[h]) for h in other])
    scalar=budget-(sum(p.values())-p[pair])-residual
    target=profile(sub(pair),0,1)
    local={h:profile(sub(h),h.index(pair[0]),h.index(pair[1])) for h in triples if pair in spokes[h]}
    cell_cost={}
    for c,via in target.items():
        base=dict(p);base[pair]=via
        gains=[(local[h][c] if h in local else t[h])-sum(base[e] for e in spokes[h]) for h in triples]
        cell_cost[c]=sum(base.values())+packing(pairs,[spokes[h] for h in triples],gains)
    return scalar,cell_cost

if __name__ == '__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('strings',nargs='+')
    parser.add_argument('--pair',nargs=2,type=int,required=True)
    parser.add_argument('--budget',type=int,required=True)
    args=parser.parse_args()
    cap,minimum=bounds(args.strings,tuple(args.pair),args.budget)
    print('Pair-cost cap',cap)
    print('Excluded cells',sorted(c for c,lb in minimum.items() if lb>args.budget))
