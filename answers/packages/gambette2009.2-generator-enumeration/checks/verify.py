"""Direct whole-network generation independent of the decorated-blob recurrence."""
from itertools import combinations_with_replacement,permutations,product
from collections import defaultdict
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'algorithm'))
from count import original,reduced,count,generators,heads


def level(V,arcs,retics):
    # Mark an undirected edge as a bridge only if deleting that copy disconnects its endpoints.
    inner=[[] for _ in range(V)]
    for j,(u,v) in enumerate(arcs):
        A=[[] for _ in range(V)]
        for i,(a,b) in enumerate(arcs):
            if i!=j:A[a].append(b);A[b].append(a)
        seen={u};stack=[u]
        while stack:
            for w in A[stack.pop()]:
                if w not in seen:seen.add(w);stack.append(w)
        if v in seen:inner[u].append(v);inner[v].append(u)
    seen=set();best=0
    for u in range(V):
        if u in seen:continue
        comp={u};stack=[u];seen.add(u)
        while stack:
            for w in inner[stack.pop()]:
                if w not in seen:seen.add(w);comp.add(w);stack.append(w)
        best=max(best,len(comp&retics))
    return best


def graphs(leaves,retics):
    found={}
    if leaves==1 and not retics:found[('atom',)]=0
    for sinks in range(retics+1):
        splits=leaves+retics+sinks-2
        if splits<0:continue
        counts={'tree':splits,'inner':retics-sinks,'sink':sinks,**{f'L{i}':1 for i in range(leaves)}}
        types=['root'];capacity=[2];arcs=[]
        def build():
            if not any(counts.values()):
                if any(capacity):return
                groups=[[i for i,t in enumerate(types) if t==s] for s in sorted(set(types))]
                canonical=[]
                for perm in product(*(permutations(group) for group in groups)):
                    f={v:i for i,v in enumerate(sum(perm,()))}
                    canonical.append(tuple(sorted((f[a],f[b]) for a,b in arcs)))
                key=tuple((s,types.count(s)) for s in sorted(set(types))),min(canonical)
                if key not in found:found[key]=level(len(types),arcs,{i for i,t in enumerate(types) if t in ('inner','sink')})
                return
            for kind,num in counts.items():
                if not num:continue
                ins=2 if kind in ('inner','sink') else 1
                out=2 if kind=='tree' else int(kind=='inner')
                for parents in combinations_with_replacement(range(len(types)),ins):
                    if any(parents.count(a)>capacity[a] for a in parents):continue
                    j=len(types)
                    for a in parents:capacity[a]-=1;arcs.append((a,j))
                    capacity.append(out);types.append(kind);counts[kind]-=1;build();counts[kind]+=1
                    capacity.pop();types.pop()
                    for a in parents:capacity[a]+=1;arcs.pop()
        build()
    return list(found.values())


if __name__=='__main__':
    assert [len(generators(k)) for k in range(1,4)]==[1,4,65]
    fq={k:original(3,3,k) for k in range(4)}
    tested=0
    for n,r in [(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(1,2),(2,0),(2,1),(2,2),(3,0),(3,1)]:
        levels=graphs(n,r)
        for k in range(4):
            assert sum(x<=k for x in levels)==count(fq[k],n,r),(n,r,k)
            tested+=1
    print(tested,'whole-graph cells match the original multigraph convention.')
    known={1:[1,3,36,723,20280,730755],2:[1,18,1143,120078,17643570,3332111850]}
    for k,table in known.items():
        f=reduced(6,k)
        assert [count(f,n,0) for n in range(1,7)]==table
    f=reduced(6,3);marked=reduced(6,3,15)
    assert [count(f,n,0) for n in range(1,7)]==[1,210,135888,146509248,221136275265,429134798234790]
    for n in range(1,7):
        assert sum(count(marked,n,r) for r in range(16))==count(f,n,0)
    print('All twelve published reduced totals match; six level-three totals equal the marked-rank sums.')
    # Multiply the rational strict-rank-three head by 8(1-y)^10 to verify its numerator.
    from math import comb
    g=heads(24,3)
    num=[sum(8*(-1)**j*comb(10,j)*g.get((i-j,3),0) for j in range(min(10,i)+1)) for i in range(25)]
    assert num==[0,0,768,-3124,8210,-14425,17298,-14249,7892,-2730,460,20,-20,2]+[0]*11
    print('Rank-three numerator and vanishing higher coefficients agree through degree 24.')
