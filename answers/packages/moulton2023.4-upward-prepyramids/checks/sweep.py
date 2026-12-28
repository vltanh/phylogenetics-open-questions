"""Horizontal sweep recognition/certification of upward drawings of rooted Hasse diagrams."""
from functools import cache
from itertools import permutations
from pathlib import Path
import json

def interval(i,j):
    return ((1<<(j-i+1))-1)<<i

def systems(n):
    top=(1<<n)-1
    base={top,*[1<<i for i in range(n)]}
    choices=[interval(i,j) for i in range(n) for j in range(i+1,n) if interval(i,j)!=top]
    for bits in range(1<<len(choices)):
        yield base|{x for i,x in enumerate(choices) if bits>>i&1}

def covers(f):
    return {x:tuple(sorted(y for y in f if x!=y and y&x==y and not any(
        x!=z!=y and z&x==z and y&z==y for z in f))) for x in f}

def sweep(g):
    root=max(g)
    indeg={v:sum(v in children for children in g.values()) for v in g}
    indeg[root]=1
    @cache
    def find(word):
        if not word:return ()
        for i,v in enumerate(word):
            if i and word[i-1]==v:continue
            k=indeg[v]
            if word[i:i+k]!=(v,)*k:continue
            for order in permutations(g[v]):
                later=find(word[:i]+order+word[i+k:])
                if later is not None:return ((v,order),)+later
        return None
    return find((root,))


def replay(g,actions):
    head=[max(g)]
    indegrees={v:sum(v in c for c in g.values()) for v in g}
    indegrees[max(g)]=1
    assert [v for v,_ in actions] and set(v for v,_ in actions)==set(g)
    for v,children in actions:
        i=head.index(v);k=indegrees[v]
        assert head[i:i+k]==[v]*k
        assert sorted(children)==sorted(g[v])
        head[i:i+k]=children
    assert not head


def planar_rotation(g,rot):
    vertices=set(g)
    adj={v:set(g[v])|{u for u in g if v in g[u]} for v in g}
    assert set(rot)==vertices
    for v in g:assert len(rot[v])==len(adj[v]) and set(rot[v])==adj[v]
    darts={(v,w) for v in g for w in adj[v]}
    original=len(darts)
    faces=0
    while darts:
        start=next(iter(darts));u,v=start
        while (u,v) in darts:
            darts.remove((u,v))
            u,v=v,rot[v][(rot[v].index(u)+1)%len(rot[v])]
        assert (u,v)==start
        faces+=1
    assert len(g)-original//2+faces==2


def width(g,n):
    order=sorted(g,key=lambda v:((v&-v).bit_length(),-v.bit_length()))
    remaining=set(g);boundary=set();maximum=0
    for v in order:
        remaining.remove(v)
        boundary={u for u in boundary|{v} if any(z in remaining for z in g[u])}
        maximum=max(maximum,len(boundary))
        assert len(set(u.bit_length() for u in boundary))==len(boundary)
    assert maximum<=n


def biclique(p,q):
    n=2*p+q-3;top=(1<<n)-1
    mids=[interval(i,i+p+q-3) for i in range(p)]
    tips=[1<<i for i in range(n)]
    g=covers(set(mids+tips+[top]))
    right=[top]+tips[p-1:p+q-2]
    assert len(right)==q and len(set(mids+right))==p+q
    assert all(b in g[a] or a in g[b] for a in mids for b in right)
    width(g,n)


def check():
    path=Path(__file__).with_name('rotations.json')
    rotations={tuple(map(int,k.split(','))):{int(v):r for v,r in d.items()} for k,d in json.loads(path.read_text()).items()}
    seen=set()
    for n in range(1,7):
        ok=fail=0
        for f in systems(n):
            g=covers(f);width(g,n)
            if n==6:continue
            forbidden=n==5 and {6,12,15,30}<=f and 14 not in f
            result=sweep(g)
            assert (result is None)==forbidden
            if result is None:
                fail+=1;key=tuple(sorted(f));planar_rotation(g,rotations[key]);seen.add(key)
            else:
                ok+=1;replay(g,result)
        if n<=5: print(n,ok,fail)
    assert seen==set(rotations)
    for p in range(2,12):
        for q in range(3,13):biclique(p,q)
    print("Verified every interval-family boundary through six taxa and 100 explicit bicliques.")


if __name__=='__main__':check()
