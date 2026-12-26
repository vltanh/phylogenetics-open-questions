from collections import Counter
from itertools import combinations,permutations,product
from random import Random
from encode import Expanded,copies_per_taxon,disjoint_intervals,ternary_dot

def run():
    rng=Random(678)
    n=5
    variants={t:set(rng.sample(t,rng.randint(1,3))) for t in combinations(range(n),3)}
    data=Expanded(n,variants)
    m=data.m
    assert m>=16*(5*n*n)**2
    requests=0
    for t,options in variants.items():
        seen=set()
        for i,j,k in product(range(9),range(9),range(3)):
            ids=[x*m+y for x,y in zip(t,(i,j,k))]
            out=data.outgroup(ids)
            assert out//m in options
            assert all(data.outgroup(p)==out for p in permutations(ids))
            seen.add(out//m)
            requests+=1
        assert seen==options
    for x,y in permutations(range(n),2):
        assert data.outgroup([x*m,x*m+1,y*m])==y*m
    assert data.outgroup([3*m+5,3*m+6,3*m+7])==3*m+5
    box_count=0
    for d in (2,3,4):
        size=3**d
        if size<=9:
            sets=[s for k in range(1,size+1) for s in combinations(range(size),k)]
            pairs=((A,B) for A in sets for B in sets if len(A)*len(B)>4*size)
        else:
            pairs=((rng.sample(range(size),2*int(size**.5)+2),
                    rng.sample(range(size),2*int(size**.5)+2)) for _ in range(400))
        for A,B in pairs:
            assert {ternary_dot(x,y) for x in A for y in B}=={0,1,2}
            box_count+=1
    quota_tests=0
    for n in range(1,16):
        for q in range(1,15):
            seq=[(z,i) for z in range(n) for i in range(n*q+rng.randint(0,n))]
            rng.shuffle(seq)
            pieces=disjoint_intervals(seq,q)
            spans=sorted((v[0][0],v[-1][0]) for v in pieces.values())
            assert len(spans)==n and all(A[1]<B[0] for A,B in zip(spans,spans[1:]))
            quota_tests+=1
    print(f"{requests} expanded cells with permutation checks; {box_count} dot-product boxes; {quota_tests} disjoint side selections")
if __name__=='__main__':
    run()
