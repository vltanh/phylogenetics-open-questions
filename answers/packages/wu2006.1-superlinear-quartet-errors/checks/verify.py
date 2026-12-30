"""Enumerate every tree on the padded test sets; no assumptions on its shape."""
from itertools import combinations,product
from math import comb
from reduction import pad


def trees(labels):
    labels=tuple(labels)
    a,b,c=labels[:3]
    edges=(((a,-1),(b,-1),(c,-1)),)
    for j,z in enumerate(labels[3:],2):
        edges=tuple(t[:i]+t[i+1:]+((u,-j),(v,-j),(z,-j))
                    for t in edges for i,(u,v) in enumerate(t))
    return edges


def distances(edges):
    g={}
    for u,v in edges:
        g.setdefault(u,[]).append(v);g.setdefault(v,[]).append(u)
    result={}
    for leaf in (v for v in g if v>=0):
        seen={leaf:0};todo=[leaf]
        while todo:
            v=todo.pop()
            for u in g[v]:
                if u not in seen: seen[u]=1+seen[v];todo.append(u)
        for v in seen:
            if v>=0:result[leaf,v]=seen[v]
    return result


def pairing(D,scope):
    a,b,c,d=scope
    return min(((a,b,c,d),(a,c,b,d),(a,d,b,c)),
               key=lambda r:D[r[0],r[1]]+D[r[2],r[3]])


def key(q):
    a,b,c,d=q
    return tuple(sorted((tuple(sorted((a,b))),tuple(sorted((c,d))))))


def table(n,edges):
    D=distances(edges)
    return tuple(key(pairing(D,s)) for s in combinations(range(n),4))


def verify(m,r,profiles=None):
    sets=list(combinations(range(m),3))
    choices=[[(a,b,c),(a,c,b),(b,c,a)] for a,b,c in sets]
    n=m+r
    scopes=list(combinations(range(n),4))
    xx=[i for i,s in enumerate(scopes) if s[-1]<m]
    out=[i for i,s in enumerate(scopes) if s[2]<m<=s[3]]
    scaffold=[i for i in range(len(scopes)) if i not in xx and i not in out]
    unrestricted=[table(n,t) for t in trees(range(n))]
    rooted=[table(m+1,t) for t in trees(range(m+1))]
    small=list(combinations(range(m+1),4))
    tested=checked=0
    for seq in (product(*choices) if profiles is None else profiles):
        q=tuple(key(row) for row in pad(m,seq,r))
        assert len(q)==comb(n,4)
        local=tuple(key(row) for row in pad(m,seq,1))
        scores=[(sum(t[i]!=local[i] for i,s in enumerate(small) if s[-1]==m),
                 sum(t[i]!=local[i] for i,s in enumerate(small) if s[-1]<m)) for t in rooted]
        p=min(s[0] for s in scores)
        expected=min(r*c+z for c,z in scores)
        best=min(sum(a!=b for a,b in zip(t,q)) for t in unrestricted)
        assert best==expected
        if r>len(xx):assert best//r==p
        for t in unrestricted:
            S=sum(t[i]!=q[i] for i in scaffold)
            inner=sum(t[i]!=q[i] for i in xx)
            slices=[sum(t[i]!=q[i] for i in out if scopes[i][-1]==m+j) for j in range(r)]
            assert inner+S+sum(slices)>=inner+r*min(slices)
            if inner+S+sum(slices)==best:
                assert S==0 and len(set(slices))==1
                if r>len(xx): assert slices[0]==p
        tested+=1; checked+=len(unrestricted)
    print(f'm={m}, r={r}: {tested} rooted profiles, {len(unrestricted)} full trees, '
          f'{checked} tree-profile checks')


if __name__=='__main__':
    verify(4,2)
    verify(4,3)
    from random import Random
    rng=Random(2006)
    def profile():
        return [rng.choice(((a,b,c),(a,c,b),(b,c,a))) for a,b,c in combinations(range(5),3)]
    verify(5,2,[profile() for _ in range(25)])
