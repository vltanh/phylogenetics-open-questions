"""Exhaustive small event lists; independent graph-level checks.
Run python3 checks/verify.py. This is not a Lean build.
"""
from itertools import product

def events(w):
    return [(i,) for i in range(w)] + [(i,j) for i in range(w) for j in range(w) if i != j]

def graph(es):
    root = ("root",)
    t = {root:0}
    arcs = set()
    frontier = [root,root]
    for a,e in enumerate(es,1):
        i = e[0]
        p = (a,"p")
        t[p] = a
        arcs.add((frontier[i],p))
        frontier[i] = p
        if len(e) == 1:
            frontier.append(p)
        else:
            j = e[1]
            q,h = (a,"q"),(a,"h")
            t[q] = t[h] = a
            arcs.update([(frontier[j],q),(p,h),(q,h)])
            frontier[j] = q
            frontier.append(h)
    for i,parent in enumerate(frontier):
        leaf=("leaf",i)
        t[leaf]=len(es)+1
        arcs.add((parent,leaf))
    return t,arcs

def verify(t,A,n,r):
    parents={v:set() for v in t}
    children={v:set() for v in t}
    for u,v in A:
        parents[v].add(u); children[u].add(v)
    ret={v for v in t if len(parents[v])==2}
    assert len(ret)==r
    assert {v for v in t if not children[v]}=={("leaf",i) for i in range(n)}
    for v in t:
        deg=(len(parents[v]),len(children[v]))
        expected=(0,2) if v==("root",) else (1,0) if v[0]=="leaf" else (2,1) if v in ret else (1,2)
        assert deg==expected
        if children[v]:
            assert len(children[v]-ret)>=1
    for u,v in A:
        assert (t[u]==t[v]) if v in ret else (t[u]<t[v])
    # The only horizontal arcs go from nonreticulations to reticulations.
    assert all(u not in ret for u,v in A if v in ret)

def suppress(A,v):
    (p,)=[u for u,w in A if w==v]
    (q,)=[w for u,w in A if u==v]
    A.remove((p,v)); A.remove((v,q)); A.add((p,q))

def main():
    schedules=moves=0
    for n in range(2,7):
        for es in product(*(events(w) for w in range(2,n))):
            schedules+=1
            r=sum(len(e)==2 for e in es)
            t,A=graph(es)
            verify(t,A,n,r)
            for a,e in enumerate(es):
                if len(e)!=1: continue
                i=e[0]; j=1 if i==0 else 0
                ys=es[:a]+((i,j),)+es[a+1:]
                tt,B=graph(ys)
                verify(tt,B,n,r+1)
                B.remove(((a+1,"q"),(a+1,"h")))
                suppress(B,(a+1,"q")); suppress(B,(a+1,"h"))
                assert B==A
                moves+=1
            ys=tuple((e[0],1 if e[0]==0 else 0) if len(e)==1 else e for e in es)
            verify(*graph(ys),n,n-2)
    print(f"{schedules} schedules; {moves} legal graph moves")
if __name__=="__main__":
    main()
