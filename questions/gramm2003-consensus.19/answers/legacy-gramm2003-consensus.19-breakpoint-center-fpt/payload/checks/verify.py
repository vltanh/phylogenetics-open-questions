from itertools import permutations, product
from random import Random

def edge(a,b): return (min(a,b),max(a,b))
def unsigned(p): return frozenset(edge(a,b) for a,b in zip(p,p[1:]))
def signed(p):
    n=len(p)
    ends=[(2*(abs(a)-1)+(a<0),2*(abs(a)-1)+(a>0)) for a in p]
    left,right=2*n,2*n+1
    return frozenset([edge(left,ends[0][0]),edge(ends[-1][1],right)]+[edge(a[1],b[0]) for a,b in zip(ends,ends[1:])])

def solve(inputs,vertices,fixed,d,circular):
    R=inputs[0]; V=set(vertices); fixed=frozenset(fixed)
    if any(len(P-R)>2*d for P in inputs):return None
    seen=set()
    def dfs(D,F):
        if len(D)>d or len(F)>d or (D,F) in seen:return None
        seen.add((D,F));S=(R-D)|F
        adj={v:[] for v in V}
        for e in fixed|S:
            a,b=e;adj[a].append(e);adj[b].append(e)
        for v in V:
            if len(adj[v])>2:
                for e in set(adj[v][:3])&(R-D):
                    q=dfs(D|{e},F)
                    if q is not None:return q
                return None
        rem=set(V); cycles=[]; paths=[];full=False
        while rem:
            root=next(iter(rem)); comp={root}; stack=[root]; E=set()
            while stack:
                v=stack.pop()
                for e in adj[v]:
                    E.add(e);a,b=e;u=b if a==v else a
                    if u not in comp:comp.add(u);stack.append(u)
            rem-=comp
            if len(E)==len(comp):
                if circular and comp==V:full=True
                else:cycles.append(E)
        cuts=[C&(R-D) for C in cycles]
        if any(not C for C in cuts) or len(D)+len(cuts)>d:return None
        for P in inputs:
            if len(P-S)+len(cuts)>d:
                for e in P-R-F:
                    q=dfs(D,F|{e})
                    if q is not None:return q
                for C in cuts:
                    for e in C-P:
                        q=dfs(D|{e},F)
                        if q is not None:return q
                return None
        T=set(S)-{next(iter(C)) for C in cuts}
        if full:return frozenset(T)
        adj={v:[] for v in V}
        for a,b in fixed|T:adj[a].append(b);adj[b].append(a)
        rem=set(V)
        while rem:
            a=next(v for v in rem if len(adj[v])<=1); prev=None;b=a
            while True:
                rem.remove(b); nxt=[v for v in adj[b] if v!=prev]
                if not nxt:break
                prev,b=b,nxt[0]
            paths.append((a,b))
        for (_,b),(a,_) in zip(paths,paths[1:]):T.add(edge(a,b))
        if circular:T.add(edge(paths[-1][1],paths[0][0]))
        return frozenset(T)
    return dfs(frozenset(),frozenset())

def check():
    rng=Random(19); count=0
    for n in range(2,7):
        for sg in (False,True):
            if sg and n>5:continue
            V=range(2*n+2 if sg else n)
            fixed=[(2*i,2*i+1) for i in range(n+1)] if sg else []
            if sg: allp=list({signed([a*s for a,s in zip(p,signs)]) for p in permutations(range(1,n+1)) for signs in product((-1,1),repeat=n)})
            else:allp=list({unsigned(p) for p in permutations(V)})
            for _ in range(180):
                P=rng.sample(allp,min(len(allp),rng.randrange(1,7)))
                d=rng.randrange(n+1)
                ans=solve(P,V,fixed,d,sg)
                want=any(all(len(p-t)<=d for p in P) for t in allp)
                assert (ans is not None)==want,(sg,n,P,d,ans,want)
                if ans is not None:assert ans in allp and all(len(p-ans)<=d for p in P),(sg,n,P,d,ans)
                count+=1
    print('passed',count,'random decision instances')
if __name__=='__main__':check()
