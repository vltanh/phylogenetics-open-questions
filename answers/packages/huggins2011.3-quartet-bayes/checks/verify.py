"""Check the loss conversion directly using restrictions of unrooted labelled trees."""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from math import comb
from random import Random


@lru_cache(None)
def hierarchies(mask):
    if mask.bit_count() == 1:
        return [frozenset()]
    out = []
    part = (mask-1) & mask
    while part:
        if part & -mask:
            for a,b in product(hierarchies(part),hierarchies(part^mask)):
                out.append(a|b|{mask})
        part = (part-1) & mask
    return out


def resolved(sides, n):
    output = set()
    for quad in combinations(range(n),4):
        mask = sum(1 << i for i in quad)
        for a in sides:
            p = a & mask
            if p.bit_count()==2:
                output.add((mask,min(p,mask^p)))
                break
    return frozenset(output)


def main():
    rng = Random(85)
    comparisons = 0
    for n in (4,5,6):
        ingroup=(1<<(n-1))-1
        binary=[h-{ingroup} for h in hierarchies(ingroup)]
        alltrees={frozenset(s) for b in binary for r in range(len(b)+1) for s in combinations(b,r)}
        Q={s:resolved(s,n) for s in alltrees}
        assert all(len(Q[s])==comb(n,4) for s in binary)
        if n==4:
            for s in binary:
                assert sum(F(len(Q[s]^Q[t]),6) for t in binary)==F(2,3)
            assert sum(F(len(Q[t]),6) for t in binary)==F(1,2)
        for profile in [rng.choices(b,k=5) for b in (binary,sorted(alltrees,key=sorted)) for _ in range(12)]:
            weights=list(map(F,[1,2,3,4,5]))
            weights=[v/sum(weights) for v in weights]
            support=Counter()
            for t,w in zip(profile,weights,strict=True):
                for q in Q[t]:
                    support[q]+=w
            expected_size=sum(w*len(Q[t]) for t,w in zip(profile,weights,strict=True))
            for s in alltrees:
                raw=sum(w*len(Q[t]^Q[s])/2 for t,w in zip(profile,weights,strict=True))
                assert raw==(len(Q[s])+expected_size)/2 - sum(support[q] for q in Q[s])
                comparisons+=1
    print(comparisons,"literal risk comparisons, 4–6 taxa; exact quartet-star witness")


if __name__ == "__main__":
    main()
