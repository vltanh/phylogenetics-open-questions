"""Independent input-space audit and signed two-parent score tests."""
from itertools import combinations,combinations_with_replacement,product
from random import Random
from graph import Graph,blocks,full_display,graft,substitute,tree
from attachments import failures
from hierarchy import hierarchy
from reconstruct import reconstruct
from oracle import four_profiles


def rows(n,mask):
    return [(min(q[(j+1)%3],q[(j+2)%3]),max(q[(j+1)%3],q[(j+2)%3]),x)
            for i,q in enumerate(combinations(range(n),3)) for j,x in enumerate(q) if mask&(1<<(3*i+j))]


def legal(g,n):
    par,kids=g.maps()
    assert len(g.labels)==n and len(g.edges)==len(set(g.edges))
    for v in g.vertices():
        deg=len(par[v]),len(kids[v])
        if v==g.root:
            assert deg==(0,0 if n==1 else 2)
        elif v in g.labels.values():
            assert deg==(1,0)
        else:
            assert deg in ((1,2),(2,1))
    for b in blocks(g):
        assert sum(len(par[v])==2 for v in b)<=2
        assert sum(u in b and v not in b for u,v in g.edges)>=3



def planted_witnesses(rng):
    # A type-2c generator with a labelled pendant leaf on each side.
    edges = (
        (0, 1), (0, 2), (1, 3), (1, 12), (2, 4), (2, 13),
        (3, 5), (3, 6), (4, 7), (4, 8),
        (5, 9), (5, 14), (7, 9), (7, 16),
        (6, 10), (6, 15), (8, 10), (8, 17), (9, 18), (10, 19),
    )
    labels = dict(enumerate(range(12, 20)))
    source = Graph(0, edges, labels)
    for _ in range(12):
        clade = rng.choice(list(labels))
        witness = substitute(source, {
            taxon: tree((taxon, 8)) if taxon == clade else tree(taxon)
            for taxon in labels
        })
        profile = sorted(full_display(witness))
        groups = {}
        for resolution in profile:
            groups.setdefault(tuple(sorted(resolution)), []).append(resolution)
        data = [
            resolution
            for group in groups.values()
            for resolution in rng.sample(group, rng.randint(1, len(group)))
        ]
        result, _ = reconstruct(reversed(range(9)), data)
        assert result is not None
        legal(result, 9)
        assert set(data) <= full_display(result)
    print("Dense restrictions of nested planted type-2c networks reconstructed and checked.")


def verify():
    rng=Random(652)
    masks=four_profiles()
    yes=0
    for cells in product(range(1,8),repeat=4):
        m=sum(v<<(3*i) for i,v in enumerate(cells))
        data=rows(4,m)
        g,_=reconstruct(range(4),data)
        ok=any((target&m)==m for target in masks)
        assert (g is not None)==ok,(m,ok)
        if ok:
            legal(g,4)
            assert set(data)<=full_display(g)
            yes+=1
    print(f"All 2,401 dense four-leaf inputs checked against {len(masks)} direct DAG profiles: {yes} yes.")

    cases=0
    base=tree(((0,1),(2,(3,4))),stem=True)
    for i,j in combinations_with_replacement(range(len(base.edges)),2):
        child=None if i==j else 5
        g=graft(base,i,j,child)
        x=20
        data=[]
        for a,b in combinations(sorted(g.labels),2):
            data.extend([(a,b,x,rng.randint(-5,5)),(a,x,b,rng.randint(-5,5)),(b,x,a,rng.randint(-5,5))])
        loss=failures(g,x,data)
        for u,v in combinations_with_replacement(range(len(g.edges)),2):
            display=full_display(graft(g,u,v,x))
            assert loss[u][v]==sum(w for a,b,c,w in data if (min(a,b),max(a,b),c) not in display)
            cases+=1
    print(f"{cases} signed attachment-pair scores checked by independent switches; includes equal arcs and dummy tips.")

    scaffold=tree((0,(1,2)),stem=True)
    for rank in range(1,5):
        i,j=rng.choices(range(len(scaffold.edges)),k=2)
        scaffold=graft(scaffold,i,j,2+rank)
        data=[t for a,b in combinations(sorted(scaffold.labels),2)
              for t in [(a,b,20,3),(a,20,b,-2),(b,20,a,4)]]
        scores=failures(scaffold,20,data)
        for _ in range(20):
            u,v=rng.choices(range(len(scaffold.edges)),k=2)
            disp=full_display(graft(scaffold,u,v,20))
            assert scores[u][v]==sum(w for a,b,c,w in data if (min(a,b),max(a,b),c) not in disp)
    print("80 additional independently switched parent pairs on rank-one through rank-four scaffolds.")

    for n in range(2,10):
        for _ in range(15):
            ll=range(n)
            m=sum(rng.randrange(1,8)<<(3*i) for i,q in enumerate(combinations(ll,3)))
            obs=rows(n,m)
            expected={frozenset(c) for ell in range(1,n+1) for c in combinations(ll,ell)
                      if all(not (((a in c)!=(b in c)) and z in c) for a,b,z in obs)}
            assert set(hierarchy(ll,obs))==expected
    print("120 additional SN hierarchies checked by direct subset closure.")
    planted_witnesses(rng)

if __name__=="__main__":
    verify()
