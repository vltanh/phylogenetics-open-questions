from itertools import combinations, product
from fractions import Fraction as F
from collections import deque

def trees(n):
    trees=[{frozenset((0,n)),frozenset((1,n)),frozenset((2,n))}]
    for x in range(3,n):
        out=[]
        v=n+x-2
        for E in trees:
            for e in E:
                a,b=tuple(e)
                out.append((E-{e})|{frozenset((a,v)),frozenset((b,v)),frozenset((x,v))})
        trees=out
    return trees

def distances(E,n):
    g={}
    for e in E:
        a,b=tuple(e); g.setdefault(a,[]).append(b);g.setdefault(b,[]).append(a)
    D={}
    for a in range(n):
        d={a:0};q=deque([a])
        while q:
            x=q.popleft()
            for y in g[x]:
                if y not in d: d[y]=d[x]+1;q.append(y)
        for b in range(n): D[a,b]=d[b]
    return D

def pairings(Q):
    a,b,c,d=Q
    return [((a,b),(c,d)),((a,c),(b,d)),((a,d),(b,c))]

def topology(D,Q):
    vals=[D[a,b]+D[c,d] for (a,b),(c,d) in pairings(Q)]
    m=min(vals)
    assert vals.count(m)==1 and sorted(vals)[1]==sorted(vals)[2]
    return vals.index(m)

def weights(Q,A):
    P=pairings(Q);l=[a for a in Q if a in A];r=[a for a in Q if a not in A]
    if len(l)==2:
        q=F(2,5) if sum(Q)%2 else F(1,5);p=1-2*q
        ps=[p if set(x)==set(l) or set(y)==set(l) else q for x,y in P]
    elif len(l) in (1,3):
        triple=set(l if len(l)==3 else r)
        pairs=sorted(combinations(sorted(triple),2))
        ps=[F([1,3,6][pairs.index(tuple(sorted(x if set(x)<=triple else y)))],10) for x,y in P]
    else: ps=[F(1,7),F(2,7),F(4,7)]
    return [(3*p-1)**2 for p in ps]

def main():
    count=0
    for n in range(4,8):
        A=set(range(n//2));B=set(range(n))-A
        Qs=list(combinations(range(n),4));W={Q:weights(Q,A) for Q in Qs}
        compatible=0;best=None;best_good=True
        for E in trees(n):
            D=distances(E,n);Qtop={Q:topology(D,Q) for Q in Qs}
            score=sum((W[Q][Qtop[Q]] for Q in Qs),F())
            wrong=[]
            for Q in Qs:
                l=set(Q)&A
                if len(l)==2:
                    j=next(i for i,(x,y) in enumerate(pairings(Q)) if set(x)==l or set(y)==l)
                    if Qtop[Q]!=j: wrong.append((Q,j))
            good=not wrong
            compatible+=good
            if best is None or score>best:best=score;best_good=good
            elif score==best:best_good &=good
            gains=[]
            for a,b in product(sorted(A),sorted(B)):
                G={}
                for u,v in product(range(n),repeat=2):
                    G[u,v]=D[u,v] if ((u in A)==(v in A)) else (D[u,b]+1+D[a,v] if u in A else D[v,b]+1+D[a,u])
                # Metric triangle and valid strictly resolved quartet condition.
                assert all(G[u,v]<=G[u,z]+G[z,v] for u,v,z in product(range(n),repeat=3))
                gains.append(sum((W[Q][topology(G,Q)] for Q in Qs),F())-score)
                count+=1
            expected=sum(gains,F())/len(gains)
            actual=sum((W[Q][j]-W[Q][Qtop[Q]] for Q,j in wrong),F())
            assert expected==actual and (not wrong or expected>0)
        assert best_good
        print({'n':n,'trees':len(trees(n)),'bridge_compatible':compatible,'all_maximizers_preserve_bridge':best_good})
    print('exact grafts checked',count)


if __name__ == "__main__":
    main()
