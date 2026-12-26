from itertools import combinations,product
from random import Random
from enumerate_networks import dense_family
from exact import histogram,rank_two_three
from graphs import materialize,switched_mask,invariant


def rows(n,mask):
    return [(q[(j+1)%3],q[(j+2)%3],x) for i,q in enumerate(combinations(range(n),3))
            for j,x in enumerate(q) if mask & (1 << (3*i+j))]


def pack(values):
    return sum(v<<(3*i) for i,v in enumerate(values))


def audit_outputs(n,f,wanted,absent):
    seen=set()
    for obj in f:
        root,edges=materialize(obj,range(n))
        assert len(set(edges))==len(edges)
        m=switched_mask(n,root,edges)
        assert m&wanted==wanted and not m&absent
        signature=invariant(n,root,edges)
        assert signature not in seen
        seen.add(signature)
    assert len(seen)==f.count
    return len(seen)


def verify():
    h4=histogram(4,"reduced")
    total=0
    for values in product(range(1,8),repeat=4):
        wanted=pack(values)
        f=dense_family(range(4),1,rows(4,wanted))
        assert f.count==sum(v for m,v in h4.items() if m&wanted==wanted)
        total+=audit_outputs(4,f,wanted,0)
    h3=rank_two_three()
    for wanted,absent in product(range(1,8),range(8)):
        f=dense_family(range(3),2,rows(3,wanted),rows(3,absent))
        assert f.count==sum(v for m,v in h3.items() if m&wanted==wanted and not m&absent)
        total+=audit_outputs(3,f,wanted,absent)
    seed=Random(639)
    h5=histogram(5,"reduced")
    for _ in range(30):
        m=seed.choice(tuple(h5))
        wanted=pack([1<<seed.choice([j for j in range(3) if (m>>(3*i+j))&1])
                     for i in range(10)])
        absent=seed.getrandbits(30)&~m
        f=dense_family(range(5),1,rows(5,wanted),rows(5,absent))
        assert f.count==sum(v for t,v in h5.items() if t&wanted==wanted and not t&absent)
        total+=audit_outputs(5,f,wanted,absent)
        assert f.sample(seed) in list(f)
    wanted=pack([1]*4)
    f=dense_family(range(4),2,rows(4,wanted))
    total+=audit_outputs(4,f,wanted,0)
    print(f"2401 dense four-taxon profiles, 56 signed rank-two three-taxon queries, 30 signed five-leaf profiles, {f.count} level-two witnesses for a dense four-leaf example, {total} emitted graphs checked")


if __name__=="__main__":
    verify()
