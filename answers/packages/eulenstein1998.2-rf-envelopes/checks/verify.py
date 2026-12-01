#!/usr/bin/env python3
"""Independent finite checks of literal LCA/annotation scores and RF envelopes.

Standard-library only. These computations are evidence, not a proof. Crossings
are evaluated by the published C=L-D identity, not a new crossing enumerator.
"""
from collections import defaultdict
from functools import lru_cache
import json
from pathlib import Path
import random

@lru_cache(None)
def trees(taxa):
    if len(taxa) == 1:
        return (taxa[0],)
    out = []
    for mask in range(1 << (len(taxa)-1)):
        a = (taxa[0],) + tuple(v for i,v in enumerate(taxa[1:]) if mask >> i & 1)
        b = tuple(v for i,v in enumerate(taxa[1:]) if not mask >> i & 1)
        if b:
            out.extend((l,r) for l in trees(a) for r in trees(b))
    return tuple(out)

@lru_cache(None)
def labels(t):
    return frozenset([t]) if isinstance(t,int) else labels(t[0]) | labels(t[1])

@lru_cache(None)
def nodes(t):
    return (t,) if isinstance(t,int) else (t,) + nodes(t[0]) + nodes(t[1])

@lru_cache(None)
def clusters(t):
    return frozenset(map(labels,nodes(t)))

@lru_cache(None)
def depth(t,A):
    if isinstance(t,int):
        return 0
    if A <= labels(t[0]):
        return 1 + depth(t[0],A)
    if A <= labels(t[1]):
        return 1 + depth(t[1],A)
    return 0

def caterpillar(t):
    return isinstance(t,int) or (
        (isinstance(t[0],int) or isinstance(t[1],int)) and
        caterpillar(t[0]) and caterpillar(t[1]))

def maximal(g,s):
    return caterpillar(s) and all(depth(s,labels(u)) == 0
        for u in nodes(g) if not isinstance(u,int))

@lru_cache(None)
def scores(g,s):
    assert labels(g) == labels(s)
    assert len(nodes(g)) == 2*len(labels(g))-1
    assert len(nodes(s)) == 2*len(labels(s))-1
    d = {u: depth(s,labels(u)) for u in nodes(g)}
    image = {u: min((labels(v) for v in nodes(s) if labels(u) <= labels(v)),key=len)
             for u in nodes(g)}
    M = D = O = T = E = 0
    occupancy = {labels(v):0 for v in nodes(s) if v != s}
    for u in nodes(g):
        if isinstance(u,int):
            continue
        a,b = u
        ea,eb = d[u] == d[a], d[u] == d[b]
        D += ea or eb
        O += ea != eb
        T += ea and eb
        E += int(ea) + int(eb)
        M += max(0,d[a]-d[u]-1) + max(0,d[b]-d[u]-1)
        for child in u:
            for clade in occupancy:
                if image[child] <= clade < image[u]:
                    occupancy[clade] += 1
    L, C = M+O, M+O-D
    DC = L-2*D
    # Independent original annotation: visit the part of S below mu(u),
    # then count boundary children which stop meeting both duplication sides.
    annotated = 0
    for u in nodes(g):
        if isinstance(u,int):
            continue
        a,b = u
        if not (d[u] == d[a] or d[u] == d[b]):
            continue
        A,B = labels(a),labels(b)
        for p in nodes(s):
            if isinstance(p,int) or not labels(p) <= image[u]:
                continue
            if labels(p) & A and labels(p) & B:
                for v in p:
                    annotated += not (labels(v) & A and labels(v) & B)
    assert annotated == L, (g,s,L,annotated)
    assert all(q >= 1 for q in occupancy.values())
    assert sum(q-1 for q in occupancy.values()) == DC
    k = len(clusters(g)-clusters(s))
    assert sum(q >= 2 for q in occupancy.values()) == k
    Q = sum(d[u] for u in nodes(g) if not isinstance(u,int))
    sackin = sum(depth(s,frozenset([a])) for a in labels(s))
    n = len(labels(g))
    assert M+Q+2*n-2 == sackin+E
    assert E == D+T and D == O+T and M == C+T
    assert E <= max(0,n-2)
    assert 2*sackin <= n*n+n-2
    assert (2*sackin == n*n+n-2) == caterpillar(s)
    return dict(k=k,M=M,C=C,L=L,DC=DC,D=D,O=O,T=T)

def cut(t,A,x):
    if labels(t) == A:
        return x
    return t if isinstance(t,int) else (cut(t[0],A,x),cut(t[1],A,x))

@lru_cache(None)
def decompose(g,s):
    if clusters(g) == clusters(s):
        return ()
    common = (clusters(g)&clusters(s)) - {labels(g)}
    proper = [A for A in common if len(A) >= 2]
    if not proper:
        return ((g,s),)
    A = min(proper,key=lambda v:(len(v),tuple(sorted(v))))
    ga = next(v for v in nodes(g) if labels(v) == A)
    sa = next(v for v in nodes(s) if labels(v) == A)
    fresh = min(labels(g))-1
    return decompose(ga,sa) + decompose(cut(g,A,fresh),cut(s,A,fresh))

def check(g,s):
    a = scores(g,s)
    k = a['k']
    ds = decompose(g,s)
    assert sum(len(labels(gc))-2 for gc,sc in ds) == k
    assert all(len(labels(gc)) >= 3 for gc,sc in ds)
    for key in ('M','C','L','DC','D','O','T'):
        assert sum(scores(gc,sc)[key] for gc,sc in ds) == a[key]
    if k == 0:
        assert a['M'] == a['C'] == a['L'] == 0
    else:
        eq = len(ds) == 1 and maximal(*ds[0])
        for key,offset in (('M',3),('C',3),('L',5)):
            bound = k*(k+offset)//2
            assert a[key] <= bound
            assert (a[key] == bound) == eq, (g,s,a,ds,key)
        # Published lower-bound consequences, not the new theorem claimed here.
        assert a['M'] >= k+1 and a['C'] >= k+1 and a['L'] >= k+2
    return a

def comb(n):
    return 0 if n == 0 else (n,comb(n-1))

def marked(x,n):
    return (x,0) if n == 0 else (n,marked(x,n-1))

def random_tree(taxa,rng):
    if len(taxa) == 1:
        return taxa[0]
    taxa = list(taxa)
    rng.shuffle(taxa)
    split = rng.randrange(1,len(taxa))
    return (random_tree(taxa[:split],rng),random_tree(taxa[split:],rng))

def main():
    report = {'status':'PASS','lean_compiled':False,'exhaustive':[]}
    total = 0
    for n in range(2,6):
        extrema = defaultdict(lambda:{key:[10**9,0] for key in ('M','C','L')})
        ts = trees(tuple(range(n)))
        for g in ts:
            for s in ts:
                a = check(g,s)
                for key in ('M','C','L'):
                    q = extrema[a['k']][key]
                    q[0],q[1] = min(q[0],a[key]),max(q[1],a[key])
        pairs = len(ts)**2
        total += pairs
        report['exhaustive'].append(dict(taxa=n,trees=len(ts),ordered_pairs=pairs,
                                         extrema=dict(extrema)))
    report['exhaustive_ordered_pairs'] = total
    for k in range(41):
        g,s = marked(k+1,k),comb(k+1)
        a = check(g,s)
        assert a['k'] == k and 2*a['M'] == 2*a['C'] == k*(k+3)
        assert 2*a['L'] == k*(k+5)
        for fresh in range(k+2,k+5):
            g,s = (fresh,g),(fresh,s)
            assert check(g,s) == a
    report['witnesses'] = {'k_min':0,'k_max':40,'padding_steps_each':3}
    rng = random.Random(199802)
    for n in range(6,10):
        for _ in range(100):
            check(random_tree(range(n),rng),random_tree(range(n),rng))
    report['random_pairs'] = {'count':400,'taxa':[6,7,8,9],'seed':199802}
    out = Path(__file__).with_name('results.json')
    out.write_text(json.dumps(report,indent=2,sort_keys=True)+'\n')
    print(json.dumps({k:v for k,v in report.items() if k!='exhaustive'},sort_keys=True))

if __name__ == '__main__':
    main()
