"""Compare a literal relation closure and canonical quotient DAG with the SN algorithm."""
from itertools import combinations, product
from random import Random
from canonical import pair, required_survivors, cyclic_family


def analyze(n, req, forb):
    def pairs(t):
        x,y,z=t
        return pair(x,y),pair(x,z),pair(y,z)
    S={pair(i,i) for i in range(n)} | {p for t in req for p in pairs(t)}
    B={(a,p) for t in req for a,b,c in [pairs(t)] for p in (b,c)}
    Q=B | {(p,p) for p in S}
    while True:
        while True:
            prev=set(Q)
            for u,v in prev:
                for w,z in prev:
                    if v==w:
                        Q.add((u,z))
                    if v==z:
                        Q.update((pair(x,y),v) for x,y in product(u,w) if pair(x,y) in S)
            if Q==prev:
                break
        for t in forb:
            a,b,c=pairs(t)
            p={(a,b),(a,c),(b,c),(c,b)}
            h={(b,a),(c,a)}
            if Q & (p|h)==p:
                Q.update(h)
                break
        else:
            break
    # Definition 3.4 classes and order, constructed without using any SN test.
    cls={p:frozenset(q for q in S if (p,q) in Q and (q,p) in Q) for p in S}
    le={(cls[p],cls[q]) for p,q in Q}
    vertices=set(cls.values())
    def lca(p):
        anc={q for q in vertices if all((cls[pair(i,i)],q) in le for i in p)}
        return next((s for s in anc if all((s,q) in le for q in anc)),None)
    def displays(t):
        a,b,c=map(lca,pairs(t))
        return None not in (a,b,c) and b==c and a!=b and (a,b) in le
    return {t for t in req if displays(t)}, Q


def all_triples(n):
    return [(x,y,z) for g in combinations(range(n),3) for z in g for x,y in [sorted(set(g)-{z})]]


def main():
    three=all_triples(3)
    rng=Random(260624415)
    instances=0
    for mask,bits in product(range(8),repeat=2):
        r=[t for i,t in enumerate(three) if mask>>i&1]
        f=[t for i,t in enumerate(three) if bits>>i&1]
        assert analyze(3,r,f)[0]==required_survivors(3,r,f)
        instances+=1
    for n in (4,5):
        ts=all_triples(n)
        for _ in range(125):
            r=rng.sample(ts,rng.randrange(1,len(ts)+1))
            f=rng.sample(ts,rng.randrange(len(ts)+1))
            assert analyze(n,r,f)[0]==required_survivors(n,r,f)
            instances+=1
    for n in range(4,13):
        r=cyclic_family(n)
        assert len(r)==len(set(frozenset(t) for t in r))==n*(n-1)*(n-2)//6
        assert not any({x,y}=={0,2} for x,y,z in r)
        assert (0,1,2) in r and not required_survivors(n,r)
        if n<=6:
            survived,Q=analyze(n,r,[])
            assert not survived and (pair(0,2),pair(0,1)) in Q
    print(f"{instances} comparisons with the canonical quotient; dense zero examples n=4..12.")


if __name__=='__main__':
    main()
