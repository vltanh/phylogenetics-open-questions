"""Finite sanity checks, not the proof of the universal theorem."""
from itertools import permutations, product

def bad(arcs, r):
    return sum(w for x, y, w in arcs if r[x] <= r[y])

def cost(arcs, d, tie_multiplier=1):
    return sum(w*(0 if d[x]>d[y] else 2 if d[x]<d[y] else tie_multiplier)
               for x,y,w in arcs)

def check(n, arcs):
    ranks=list(permutations(range(n)))
    optimum=min(2*bad(arcs,r) for r in ranks)
    profiles=list(product(range(n),repeat=n))
    assert optimum == min(cost(arcs,d) for d in profiles)
    for d in profiles:
        rp=[(n+1)*d[x]+x for x in range(n)]
        rm=[(n+1)*d[x]+n-x for x in range(n)]
        assert len(set(rp))==len(set(rm))==n
        assert bad(arcs,rp)+bad(arcs,rm)<=cost(arcs,d)
        assert 2*min(bad(arcs,rp),bad(arcs,rm))<=cost(arcs,d)
        assert 2*min(bad(arcs,rp),bad(arcs,rm))<=cost(arcs,d,2)

if __name__ == "__main__":
    pairs=[(i,j) for i in range(3) for j in range(3) if i!=j]
    for w in product(range(3),repeat=len(pairs)):
        check(3,[(i,j,a) for (i,j),a in zip(pairs,w) if a])
    print("PASS: all 729 weighted loopless three-vertex digraphs (weights 0,1,2)")
