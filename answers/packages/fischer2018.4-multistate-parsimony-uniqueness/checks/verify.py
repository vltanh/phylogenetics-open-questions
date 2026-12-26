#!/usr/bin/env python3
"""Independent graph/Fitch checks; exact arithmetic; no Lean sources read.
The bounded checks are evidence, not the proof of the all-n statement.
"""
from collections import Counter
from itertools import combinations,product
from pathlib import Path
import json,random
from model import trees,tree_adj,fw,parts

def oriented_splits(edges,n):
    graph=tree_adj(edges);full=(1<<n)-1;out=set()
    for a,b in edges:
        todo=[a];seen={b};side=0
        while todo:
            u=todo.pop()
            if u in seen:continue
            seen.add(u)
            if u<n:side|=1<<u
            todo+=graph[u]
        out.update((side,full^side))
    return frozenset(out)

def deck(S,n):return frozenset((x,A&~(1<<x)) for x in range(n) for A in S)

def random_tree(n,rng):
    edges=[(0,n),(1,n),(2,n)]
    for k in range(3,n):
        z=n+k-2;i=rng.randrange(len(edges));a,b=edges.pop(i)
        edges += [tuple(sorted((a,z))),tuple(sorted((b,z))),(k,z)]
    return tuple(sorted(edges))

def extension_minimum(edges,n,states):
    internal=sorted({v for e in edges for v in e if v>=n});best=len(edges)
    for extension in product(range(max(states)+1),repeat=len(internal)):
        s=dict(enumerate(states));s.update(zip(internal,extension))
        best=min(best,sum(s[u]!=s[v] for u,v in edges))
    return best

def singleton_partition(w,n):
    x,A=w;B=((1<<n)-1) ^ (A|(1<<x))
    assert not A&(1<<x) and A.bit_count()>=2 and B.bit_count()>=2
    return tuple(sorted((1<<x,A,B)))

def check_pair(S,U,n):
    full=(1<<n)-1;D=U-S;ST,SU=deck(S,n),deck(U,n);W=SU-ST
    assert len(ST)==len(SU)==n*(4*n-8)
    assert len(W)==len(ST-SU)
    raw=0
    for A in D:
        assert min(A.bit_count(),(full^A).bit_count())>=2
        repairs=[x for x in range(n) if (A^(1<<x)) in S]
        if n>=5:assert len(repairs)<=3
        for x in range(n):
            assert ((x,A&~(1<<x)) in ST)==(x in repairs)
            raw += ((x,A&~(1<<x)) in W)
    assert raw<=2*len(W)
    if n>=5:assert (n-3)*len(D)<=raw
    for WW in [W,ST-SU]:
        fibers=Counter(singleton_partition(w,n) for w in WW)
        assert all(count==2 for count in fibers.values())
    return len(D)//2,len(W)//2

def main():
    counts=Counter();five=Counter();mins={}
    for n in (4,5,6):
        tt=trees(n);ss=[oriented_splits(E,n) for E in tt]
        assert len(set(ss))==len(tt)=={4:3,5:15,6:105}[n]
        binary=list(parts(n,2));ternary=list(parts(n,3))
        bp=[[fw(E,n,c) for c in binary] for E in tt]
        tp=[[fw(E,n,c) for c in ternary] for E in tt]
        counts['graph_trees']+=len(tt)
        counts['Fitch_partition_evaluations']+=len(tt)*(len(binary)+len(ternary))
        for i in (0,len(tt)//2,len(tt)-1):
            for c in (binary+ternary)[::max(1,(len(binary)+len(ternary))//12)]:
                assert fw(tt[i],n,c)==extension_minimum(tt[i],n,c)
                counts['direct_extension_checks']+=1
        for i,S in enumerate(ss):
            for j,U in enumerate(ss):
                d,W=check_pair(S,U,n);counts['ordered_graph_pairs']+=1
                if n==5:five[(d,W)]+=1
                b=sum(bp[j][k]-2 for k,v in enumerate(bp[i]) if v==2)
                c=sum(tp[j][k]-2 for k,v in enumerate(tp[i]) if v==2)
                assert b>=-d and c>=W
                for r in (3,4,20):
                    gap=r*(r-1)*(b+(r-2)*c)
                    assert gap>=r*(r-1)*((r-2)*W-d)
                    counts['score_gap_checks']+=1
                    if d:
                        if n==4:assert gap==-r*(r-1)
                        else:assert gap>0
                        key=f'n={n},r={r}';mins[key]=min(mins.get(key,gap),gap)
                if n>=5 and d:assert W>d
        if n==5:
            pairs=list(combinations(range(5),2));literal=[];full=31
            for A,B in combinations(pairs,2):
                if set(A)&set(B):continue
                aa=sum(1<<x for x in A);bb=sum(1<<x for x in B)
                sides={1<<x for x in range(5)}|{full^(1<<x) for x in range(5)}
                literal.append(frozenset(sides|{aa,bb,full^aa,full^bb}))
            assert set(literal)==set(ss) and len(literal)==15
            for S in literal:
                for U in literal:
                    assert 2*len(U-S)<=len(deck(S,5)-deck(U,5))
                    counts['literal_five_certificates']+=1
    assert five=={(0,0):15,(1,2):60,(2,4):120,(2,5):30}
    rng=random.Random(20261129)
    for n in (7,8,10,20,40):
        for _ in range(12):
            check_pair(oriented_splits(random_tree(n,rng),n),oriented_splits(random_tree(n,rng),n),n)
            counts['larger_split_pairs']+=1
    report={'status':'passed','method':'independent graph/Fitch and direct-extension checks; no Lean compilation',
      'counts':dict(counts),'five_taxon_table':[dict(d=d,W=W,ordered_pairs=v) for (d,W),v in sorted(five.items())],
      'minimum_labelled_score_gaps':mins,
      'scope':'All ordered binary graph-tree pairs for n=4,5,6; all unordered two/three-state partitions; extra deterministic larger split pairs.'}
    Path(__file__).with_name('results.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report,indent=2))
if __name__=='__main__':main()
