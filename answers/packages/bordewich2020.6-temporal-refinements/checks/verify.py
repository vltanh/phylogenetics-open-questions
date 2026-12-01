"""Check returned graphs and compare resolution search to direct nonbinary picking."""
from itertools import combinations,product
from random import Random
from temporal import picking,search,refinements,profile_statistics


def verify_graph(nw,taxa,profile,k,binary):
    root,times,arcs=nw
    nodes=set(times)
    parents={x:{u for u,v in arcs if v==x} for x in nodes}
    child={x:{v for u,v in arcs if u==x} for x in nodes}
    retic={x for x in nodes if len(parents[x])>1}
    assert sum(len(parents[x])-1 for x in retic)<=k
    for x in nodes:
        assert (not parents[x])==(x==root)
        assert (not child[x])==(x in taxa)
        assert (not child[x]) or child[x]-retic
        if x in retic:
            assert len(child[x])==1 and (not binary or len(parents[x])==2)
        elif child[x]:
            assert len(child[x])==2
    for a,b in arcs:
        assert times[a]==times[b] if b in retic else times[a]<times[b]
    codes=set()
    order=tuple(retic)
    for selected in product(*(parents[r] for r in order)):
        unused={(u,r) for r,p in zip(order,selected) for u in parents[r]-{p}}
        clusters=set()
        def collect(v):
            d=frozenset((v,)) if v in taxa else frozenset().union(*(collect(w) for w in child[v] if (v,w) not in unused))
            if 1<len(d)<len(taxa):
                clusters.add(d)
            return d
        assert collect(root)==taxa
        codes.add(frozenset(clusters))
    assert all(any(t<=code for code in codes) for t in profile)


if __name__=='__main__':
    rng=Random(31)
    for n in (2,3,4,5):
        taxa=frozenset(range(n))
        resolved=refinements(taxa,frozenset())
        rows=sorted({frozenset(p) for t in resolved for m in range(len(t)+1) for p in combinations(t,m)},key=repr)
        if n<5:
            profiles=[frozenset(p) for m in range(1,min(2,len(rows))+1) for p in combinations(rows,m)]
            if n==4:
                profiles.extend(frozenset(rng.sample(rows,rng.randrange(3,9))) for _ in range(70))
        else:
            profiles=[frozenset(rng.sample(rows,rng.randrange(1,8))) for _ in range(80)]
        count=0
        for profile in profiles:
            for k,binary in product((0,1,2),(False,True)):
                expected=picking(taxa,profile,k,binary)
                witness=search(taxa,profile,k,binary)
                assert (witness is None)==(expected is None),(n,k,binary,profile)
                if witness is not None:
                    verify_graph(witness,taxa,profile,k,binary)
                count+=1
        print(n,'taxa,',len(profiles),'profiles,',count,'rank/model checks')
    # One taxon has three possible donors in an otherwise balanced fixed scaffold.
    taxa=frozenset(range(4))
    rows=frozenset(frozenset((frozenset((3,y)),)) for y in range(3))
    nw=search(taxa,rows,2,False)
    assert nw
    verify_graph(nw,taxa,rows,2,False)
    assert max(sum(v==r for u,v in nw[2]) for r in nw[1])==3
    assert search(taxa,rows,2,True) is None
    for m in range(2,9):
        x=m
        taxa=frozenset(range(m+1))
        star=frozenset(frozenset((frozenset((x,y)),)) for y in range(m))
        assert picking(taxa,star,m-2,False) is None
        assert picking(taxa,star,m-1,False) is not None
        if m>=3:
            assert picking(taxa,star,2*m,True) is None
    print('Three-parent witness validated; star-family optima and binary exclusions checked through eight donors')
