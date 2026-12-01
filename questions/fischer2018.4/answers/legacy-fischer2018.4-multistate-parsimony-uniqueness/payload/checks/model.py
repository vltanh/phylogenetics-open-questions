from itertools import combinations,product
from functools import lru_cache

def trees(n):
    E=((0,n),(1,n),(2,n))
    es=[E]
    for k in range(3,n):
        z=n+k-2
        ne=[]
        for E in es:
            for uv in E:
                u,v=uv
                F=[e for e in E if e!=uv]+[tuple(sorted((u,z))),tuple(sorted((v,z))),(k,z)]
                ne.append(tuple(sorted(F)))
        es=ne
    return es

def tree_adj(E):
    a={}
    for u,v in E:
        a.setdefault(u,[]).append(v);a.setdefault(v,[]).append(u)
    return a

def splits(E,n):
    full=(1<<n)-1;a=tree_adj(E);out=set()
    for u,v in E:
        todo=[u];seen={v};s=0
        while todo:
            w=todo.pop()
            if w in seen: continue
            seen.add(w)
            if w<n:s|=1<<w
            todo+=a[w]
        if 1<s.bit_count()<n-1:out.add(min(s,full^s))
    return frozenset(out)

def delete(S,n,x):
    full=((1<<n)-1)^(1<<x);out=set()
    for s in S:
        s=s&full;t=full^s
        if 1<s.bit_count() and 1<t.bit_count():out.add(min(s,t))
    return frozenset(out)

def fw(E,n,col):
    a=tree_adj(E)
    def f(u,p):
        if u<n:return 1<<col[u],0
        ch=[f(v,u) for v in a[u] if v!=p]
        m,c=ch[0]
        for mm,cc in ch[1:]:
            q=m&mm;c+=cc
            if q:m=q
            else:m|=mm;c+=1
        return m,c
    return f(n,-1)[1]

def parts(n,k):
    def rec(v,m):
        if len(v)==n:
            if m==k-1:yield tuple(v)
            return
        for i in range(min(m+1,k-1)+1):
            yield from rec(v+[i],max(m,i))
    yield from rec([0],0)

