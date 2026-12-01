from itertools import permutations, combinations_with_replacement
from functools import lru_cache
from random import Random

def encode(p,directed):
    return frozenset((a,b) if directed else tuple(sorted((a,b))) for a,b in zip(p,p[1:]))
def solve(Qs,d,n,directed):
    R=Qs[0]
    if any(len(Q-R)>2*d for Q in Qs): return False
    def comps(G):
        adj=[set() for _ in range(n)]
        for a,b in G: adj[a].add(b); adj[b].add(a)
        rem=set(range(n)); out=[]
        while rem:
            todo=[min(rem)]; c=set()
            while todo:
                x=todo.pop()
                if x in c: continue
                c.add(x); todo.extend(adj[x]-c)
            rem-=c; es={e for e in G if e[0] in c}; out.append((c,es,adj))
        return out
    @lru_cache(None)
    def search(D,F):
        if len(D)>d or len(F)>d: return False
        G=(R-D)|F
        seen={}
        for e in sorted(G):
            for j,v in enumerate(e):
                key=(j,v) if directed else v; bucket=seen.setdefault(key,[]); bucket.append(e)
                if len(bucket)>(1 if directed else 2):
                    return any(search(D|{x},F) for x in bucket if x not in F)
        H=set(G); cycles={}
        for c,es,adj in comps(G):
            if len(es)==len(c):
                if not es-F: return False
                z=min(es-F); cycles[z]=es; H.remove(z)
        paths=[]
        for c,es,adj in comps(H):
            if directed:
                a=next(iter(c-{b for _,b in es})); b=next(iter(c-{a for a,_ in es}))
            else:
                ends=sorted(v for v in c if len(adj[v])<=1); a,b=ends[0],ends[-1]
            paths.append((a,b))
        C=H|{(b,a) if directed else tuple(sorted((b,a))) for (_,b),(a,_) in zip(paths,paths[1:])}
        assert len(C)==n-1 and len(comps(C))==1
        Q=next((Q for Q in Qs if len(Q-C)>d),None)
        if Q is None: return True
        return (any(search(D,F|{e}) for e in sorted(Q-R-F)) or any(search(D|{e},F) for e in sorted(set().union(*(es for z,es in cycles.items() if z in Q)) & (R-D-Q))))
    return search(frozenset(),frozenset())

def check():
    rng=Random(43); trials=0
    for directed in (False,True):
        for n in range(2,6):
            U=sorted(set(encode(p,directed) for p in permutations(range(n))),key=lambda x:sorted(x)); R=U[0]
            samples=combinations_with_replacement(U,2) if n<=4 else ((rng.choice(U),rng.choice(U)) for _ in range(100))
            for Q,P in samples:
                qs=[R,Q,P]; opt=min(max(len(q-w) for q in qs) for w in U)
                for d in range(n):
                    assert solve(qs,d,n,directed)==(d>=opt),(directed,n,qs,d,opt)
                    trials+=1
    print(f'{trials} unsigned decision instances checked against exhaustive optimum')
if __name__=='__main__': check()
