from itertools import combinations,product
from random import Random
from time import monotonic
from exact import histogram,rank_two_three
from constrained import constrained_optimum
from graphs import switched_mask
from optimize import optimize
from oracle import four_profiles
from weights import Weights


def terms(n,values):
    return [(q[(j+1)%3],q[(j+2)%3],q[j],values[3*i+j])
            for i,q in enumerate(combinations(range(n),3)) for j in range(3)]


def score(mask,values):
    return sum(v for j,v in enumerate(values) if mask & (1<<j))


def verify():
    rng = Random(646)
    n = 5
    data = [(a,b,c,rng.randint(-13,13)) for c in range(n)
            for a,b in combinations(set(range(n))-{c},2)]
    data += [(2,0,1,-9),(0,2,1,2)]
    weights = Weights(range(n),data)
    for a,b,c in product(range(1<<n),repeat=3):
        expected = sum(value for (i,j,k),value in weights.cells.items()
                       if (a>>i)&(b>>j)&(c>>k)&1)
        assert weights.rectangle(a,b,c)==expected
    h3 = rank_two_three()
    hard = 0
    triples = [(1,2,0),(0,2,1),(0,1,2)]
    v = (3,-8,1)
    for req,ban in product(range(8),repeat=2):
        acceptable = [m for m in h3 if (m&req)==req and not (m&ban)]
        answer = constrained_optimum(range(3),2,terms(3,v),
                                    [t for i,t in enumerate(triples) if req&(1<<i)],
                                    [t for i,t in enumerate(triples) if ban&(1<<i)])
        if acceptable:
            opt,(root,edges) = answer
            mask = switched_mask(3,root,edges)
            assert mask in acceptable and opt==score(mask,v)==max(score(m,v) for m in acceptable)
        else:
            assert answer is None
        hard += 1
    h4 = four_profiles()
    instances = 0
    for n,level,masks,vectors in [
        (3,2,h3,product(range(-2,3),repeat=3)),
        (4,0,histogram(4,"tree"),None),(4,1,histogram(4,"reduced"),None),
        (4,2,h4,None),(5,0,histogram(5,"tree"),None),(5,1,histogram(5,"reduced"),None)]:
        length = 3*len(list(combinations(range(n),3)))
        if vectors is None:
            vectors = [[rng.randint(-3,3) for i in range(length)] for _ in range(48)]
            vectors += [[1]*length,[-1]*length,[0]*length]
        for vec in vectors:
            expected = max(score(m,vec) for m in masks)
            actual,(root,arcs) = optimize(range(n),level,terms(n,vec))
            assert len(set(arcs))==len(arcs)
            m = switched_mask(n,root,arcs)
            assert m in masks and expected==actual==score(m,vec),(n,level,vec,expected,actual,m)
            instances += 1
    print(f"32,768 rectangular queries; {len(h4)} distinct four-leaf level-two profiles; "
          f"{instances} independent optimal scores and returned DAG displays checked; "
          f"{hard} hard/soft compatibility decisions checked.")


if __name__=="__main__":
    start=monotonic()
    verify()
    print(f"Elapsed seconds {monotonic()-start:.2f}")
