"""Enumerate small rooted binary generators and compute their switching coefficients."""
import argparse
from collections import Counter
from itertools import combinations,permutations,product


def connected_after_removal(edges,N,banned):
    live=set(range(N))-{banned}
    seen={next(iter(live))}
    stack=list(seen)
    while stack:
        v=stack.pop()
        for x,y in edges:
            if v in (x,y):
                w=x+y-v
                if w in live and w not in seen:
                    seen.add(w)
                    stack.append(w)
    return seen==live


def canonical(edges,kinds):
    classes=[[i for i,x in enumerate(kinds) if x==kind] for kind in 'RTHF']
    offsets=[sum(map(len,classes[:i])) for i in range(4)]
    best=None
    for perm in product(*(permutations(group) for group in classes)):
        mapping={v:off+i for group,off in zip(perm,offsets) for i,v in enumerate(group)}
        enc=tuple(sorted((mapping[a],mapping[b]) for a,b in edges))
        if best is None or enc<best:
            best=enc
    return best


def generators(r):
    found=set()
    for f in range(1,r+1):
        counts={'T':r+f-2,'H':r-f,'F':f}
        def extend(kinds,slots,edges):
            if not any(counts.values()):
                if not any(slots) and all(connected_after_removal(edges,len(kinds),i) for i in range(len(kinds))):
                    found.add(canonical(edges,kinds))
                return
            for kind in counts:
                if counts[kind]==0:
                    continue
                incoming=1 if kind=='T' else 2
                outgoing={'T':2,'H':1,'F':0}[kind]
                choices=sorted(set(combinations([v for v,n in enumerate(slots) for _ in range(n)],incoming)))
                counts[kind]-=1
                for parents in choices:
                    newslots=slots[:]
                    for v in parents:
                        newslots[v]-=1
                    extend(kinds+kind,newslots+[outgoing],edges+[(v,len(kinds)) for v in parents])
                counts[kind]+=1
        extend('R',[2],[])
    return sorted(found)


def switches(edges,terminal,sample):
    """Yield each switched rooted tree, represented by a parent table and marked leaf tips."""
    N=max(v for edge in edges for v in edge)+1
    parents={i:[] for i in range(N)}
    tips=[None]*len(sample)
    nxt=N
    for j,(source,sink) in enumerate(edges):
        v=source
        for i,s in enumerate(sample):
            if s==j:
                parents[nxt]=[v]
                v=nxt
                nxt+=1
                parents[nxt]=[v]
                tips[i]=nxt
                nxt+=1
        parents[sink].append(v)
    for i,s in enumerate(sample):
        if s>=len(edges):
            parents[nxt]=[terminal[s-len(edges)]]
            tips[i]=nxt
            nxt+=1
    branching=[v for v,P in parents.items() if len(P)==2]
    for picked in product(*[parents[v] for v in branching]):
        par={v:P[0] for v,P in parents.items() if P}
        par.update(zip(branching,picked))
        yield par,tips


def resolution_count(edges,terminal,sample):
    out=set()
    for par,tips in switches(edges,terminal,sample):
        sets=[]
        for x in tips:
            anc={x}
            while x in par:
                x=par[x]
                anc.add(x)
            sets.append(anc)
        score=[len(sets[i]&sets[j]) for i,j in [(0,1),(0,2),(1,2)]]
        assert score.count(max(score))==1
        out.add(score.index(max(score)))
    return len(out)


def coefficients(edges):
    sources={v for v,_ in edges}
    terminal=sorted(v for _,v in set(edges) if v not in sources)
    terminal=sorted(set(terminal))
    m=len(edges)+len(terminal)
    distinct=[(i,j,k,resolution_count(edges,terminal,(i,j,k))-1) for i,j,k in combinations(range(m),3)]
    repeat=[(i,j,resolution_count(edges,terminal,(i,i,j))-1) for i in range(len(edges)) for j in range(m) if j!=i]
    return terminal,[(i,j,k,v) for i,j,k,v in distinct if v],[(i,j,v) for i,j,v in repeat if v]


if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('level',type=int)
    args=cli.parse_args()
    import sys
    for k in range(1,args.level+1):
        gens=generators(k)
        print(f'level {k}: {len(gens)} generators',file=sys.stderr)
        for E in gens:
            sinks,distinct,repeat=coefficients(E)
            print(k,len(E),len(sinks),len(distinct),len(repeat))
            for line in distinct+repeat:
                print(*line)
