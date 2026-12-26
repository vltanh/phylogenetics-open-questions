#!/usr/bin/env python3
"""Independent exact checks: raw enumeration, original recursion contexts, blocks."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import importlib.util
import json
import random
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'src'))
from chained_windows import enumerate_phylo_kmers, reachable, children

COUNTS = defaultdict(int)

def key(word, sigma):
    out = 0
    for a in word:
        out = sigma*out + a
    return out

def raw_score(p, j, word):
    out = F(1)
    for i, a in enumerate(word):
        out *= p[j+i][a]
    return out

def brute(p, k, eps):
    db, wins = {}, {}
    for j in range(len(p)-k+1):
        win = {}
        for word in product(range(len(p[0])), repeat=k):
            s = raw_score(p, j, word)
            if s > eps:
                w = key(word, len(p[0]))
                win[w] = s
                db[w] = max(db.get(w, F(-1)), s)
        wins[j] = win
    return db, wins

def contexts(p, k, eps):
    """Unshared original DC calls, carrying raw thresholds; independent of plan."""
    found = defaultdict(list)
    def walk(j, h, threshold):
        found[(j, h)].append(threshold)
        if h > 1:
            a = h//2
            lm = F(1)
            for x in p[j:j+a]: lm *= max(x)
            rm = F(1)
            for x in p[j+a:j+h]: rm *= max(x)
            walk(j, a, threshold/rm)
            walk(j+a, h-a, threshold/lm)
    for j in range(len(p)-k+1): walk(j, k, eps)
    return found

def check(p, k, eps, detailed=False):
    db, wins, stats, trace = enumerate_phylo_kmers(p,k,eps,keep_windows=True,trace=detailed)
    expected, ew = brute(p,k,eps)
    assert db == expected and wins == ew, (p,k,eps,db,expected)
    assert stats.interval_evaluations == stats.intervals
    assert stats.product_probes <= 2 * stats.local_words
    COUNTS['exact_matrix_threshold_cases'] += 1
    if detailed:
        cx = contexts(p,k,eps)
        assert {v for first,v in trace} == set(cx)
        assert len(cx) == stats.intervals
        independent_local = 0
        for v, ts in cx.items():
            j,h = v
            mass = F(1)
            for c in p[j:j+h]: mass *= max(c)
            observed = trace[(0,v)]
            assert observed['threshold'] == min(ts)/mass
            union = {}
            for t in ts:
                call = {}
                for word in product(range(len(p[0])),repeat=h):
                    s = raw_score(p,j,word)
                    if s > t: call[key(word,len(p[0]))] = s/mass
                independent_local += len(call)
                union.update(call)
            assert observed['rows'] == union, (v, observed, union)
            COUNTS['cache_context_unions'] += 1
        assert stats.local_words <= independent_local
        for width in (1,2,3):
            bd,bw,_,_ = enumerate_phylo_kmers(p,k,eps,keep_windows=True,block_size=width)
            assert bd == db and bw == wins
            COUNTS['block_equivalence_cases'] += 1

def main():
    binary = [(F(i,4),1-F(i,4)) for i in range(5)]
    for m in range(1,4):
        for p in product(binary,repeat=m):
            for k in range(1,m+1):
                for eps in (F(0),F(1,16),F(1,4),F(1,2),F(1)):
                    check(p,k,eps,detailed=(m==2 and k==2))
    rng = random.Random(20261129)
    for _ in range(150):
        sigma,m = rng.choice((2,3,4)),rng.randint(2,8)
        p=[]
        for __ in range(m):
            c=[rng.randrange(5) for ___ in range(sigma)]
            if not any(c): c[0]=1
            p.append(tuple(F(x,sum(c)) for x in c))
        k=rng.randint(1,min(6,m))
        eps=rng.choice((F(0),F(1,1000),F(1,16),F(1,3),F(1)))
        check(p,k,eps,detailed=True)
    # Exact graph count and deterministic-family work separation.
    separation=[]
    for m,k in ((64,16),(256,32),(1024,64),(4096,128)):
        p=[(F(1),F(0))]*m
        _,_,s,_=enumerate_phylo_kmers(p,k,F(1,2))
        levels=(k.bit_length()-1)+1  # k is a power of two here
        expected=sum(m-h+1 for h in (2**i for i in range(levels)))
        assert s.intervals==expected and s.local_words==s.intervals
        assert s.unshared_calls==(m-k+1)*(2*k-1)
        assert s.intervals <= m*levels
        separation.append({'m':m,'k':k,'shared_calls':s.intervals,'unshared_calls':s.unshared_calls})
    for m in range(1,101):
        for k in range(1,m+1):
            nodes=reachable((j,k) for j in range(m-k+1))
            # ceil(log2 k) + 1 levels, <= two lengths per level.
            d=(k-1).bit_length()
            assert len(nodes)<=2*m*(d+1)
            # Every edge is present, with a strictly smaller positive length.
            for v in nodes:
                if v[1]>1:
                    for c in children(v): assert c in nodes and 0<c[1]<v[1]
            COUNTS['interval_graphs']+=1
    assert enumerate_phylo_kmers([(F(1),F(0))],2,F(0))[0] == {}
    print(json.dumps({'checks':dict(COUNTS),'deterministic_family':separation},indent=2))

if __name__=='__main__': main()
