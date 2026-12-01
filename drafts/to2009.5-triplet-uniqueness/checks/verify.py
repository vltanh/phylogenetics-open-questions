from itertools import combinations,product
from random import Random
from bounded_level import count_reduced
from count import count
from exact import histogram,rank_two_three
from generators import generators


def to_rows(n,mask):
    result=[]
    for i,q in enumerate(combinations(range(n),3)):
        for j,x in enumerate(q):
            if mask & (1<<(3*i+j)):
                a,b=(v for v in q if v!=x)
                result.append((a,b,x))
    return result


def verify():
    assert [len(generators(i)) for i in (1,2,3)]==[1,4,65]
    modes=("tree","reduced","binary")
    hist={mode:histogram(4,mode) for mode in modes}
    checks=0
    for bits in range(4096):
        required=to_rows(4,bits)
        for mode in modes:
            exact=sum(n for m,n in hist[mode].items() if m&bits==bits)
            assert count(range(4),required,mode)==exact
            checks+=1
    rng=Random(20261201)
    signed=0
    hist5=histogram(5,"reduced")
    for n,h in ((4,hist["reduced"]),(5,hist5)):
        width=3*len(list(combinations(range(n),3)))
        for _ in range(80):
            req=rng.getrandbits(width) & rng.getrandbits(width)
            forbid=rng.getrandbits(width) & rng.getrandbits(width) & ~req
            exact=sum(v for m,v in h.items() if m&req==req and not m&forbid)
            assert count_reduced(range(n),1,to_rows(n,req),to_rows(n,forbid))==exact
            signed+=1
    h=rank_two_three()
    for req,forbid in product(range(8),repeat=2):
        exact=sum(v for m,v in h.items() if m&req==req and not m&forbid)
        assert count_reduced(range(3),2,to_rows(3,req),to_rows(3,forbid))==exact
    prior=[(0,1,2),(0,2,4),(0,4,3),(2,4,0),(3,4,2)]
    assert [count(range(5),prior,mode) for mode in ("reduced","binary")] == [1,3]
    print(f"{checks} four-taxon count comparisons, {signed} signed four/five-taxon cases, all 64 signed three-taxon rank-two cases ({sum(h.values())} networks), and 1/4/65 generators passed")


if __name__=="__main__":
    verify()
