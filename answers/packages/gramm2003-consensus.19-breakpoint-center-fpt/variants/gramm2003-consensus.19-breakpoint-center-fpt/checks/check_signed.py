from itertools import permutations, product, combinations_with_replacement
from functools import lru_cache
from random import Random

def edge(a,b): return tuple(sorted((a,b)))
def encode(p):
    n=len(p); last=2*n; E=set()
    for g in p:
        x=2*(abs(g)-1)+(g<0); E.add(edge(last,x)); last=x^1
    E.add(edge(last,2*n+1)); return frozenset(E)
def all_orders(n):
    return [encode(tuple(a*b for a,b in zip(p,s))) for p in permutations(range(1,n+1)) for s in product((1,-1),repeat=n)]
def solve(Qs,d,n):
    R=Qs[0]; V=range(2*n+2)
    if any(len(Q-R)>2*d for Q in Qs): return False
    def components(G):
        adj={a:b for e in G for a,b in (e,e[::-1])}; rem=set(V); out=[]
        while rem:
            todo=[min(rem)]; c=set()
            while todo:
                u=todo.pop()
                if u in c: continue
                c.add(u); todo.append(u^1)
                if u in adj: todo.append(adj[u])
            rem-=c; out.append((c,[v for v in sorted(c) if v not in adj]))
        return out
    @lru_cache(None)
    def search(D,F):
        if len(D)>d or len(F)>d: return False
        G=(R-D)|F
        seen={}
        for e in sorted(G):
            for a in e:
                if a in seen:
                    return any(search(D|{x},F) for x in (e,seen[a]) if x not in F)
                seen[a]=e
        cycles={}; H=set(G)
        for c,ends in components(G):
            if not ends and len(c)<len(V):
                es={e for e in G if e[0] in c}; available=es-F
                if not available: return False
                z=min(available); cycles[z]=es; H.remove(z)
        C=set(H); paths=[ends for c,ends in components(H) if ends]
        for i,ends in enumerate(paths): C.add(edge(ends[1],paths[(i+1)%len(paths)][0]))
        assert len(C)==n+1 and len(components(C))==1
        Q=next((Q for Q in Qs if len(Q-C)>d),None)
        if Q is None: return True
        return (any(search(D,F|{x}) for x in sorted(Q-R-F)) or
                any(search(D|{x},F) for x in sorted(set().union(*(es for z,es in cycles.items() if z in Q)) & (R-D-Q))))
    return search(frozenset(),frozenset())

def check():
    trials=0
    for n in range(1,4):
        U=all_orders(n); R=U[0]
        for Q,P in combinations_with_replacement(U,2):
            qs=[R,Q,P]; optimum=min(max(len(q-w) for q in qs) for w in U)
            for d in range(n+2):
                assert solve(qs,d,n)==(d>=optimum),(n,qs,d,optimum)
                trials+=1
    rng=Random(42)
    for n,k in [(4,150),(5,60)]:
        U=all_orders(n)
        for _ in range(k):
            qs=rng.sample(U,rng.randint(2,6)); optimum=min(max(len(q-w) for q in qs) for w in U)
            for d in range(n+2):
                assert solve(qs,d,n)==(d>=optimum),(n,qs,d,optimum)
                trials+=1
    print(f'{trials} decision instances checked against exhaustive optimum')
if __name__=='__main__': check()
