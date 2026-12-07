from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import factorial, log, prod

from threshold import compositions, grid_rate, objective, product_law, projection


def partitions(n):
    return [tuple(sum(1<<i for i,c in enumerate(word) if c == b) for b in range(4))
            for word in product(range(4),repeat=n)
            if set(word) == set(range(4)) and tuple(dict.fromkeys(word)) == (0,1,2,3)]


def cuts(n,k):
    parts = partitions(n)
    triples = [sum(1<<i for i in t) for t in combinations(range(n),3)]
    all_rows = list(range(1<<n))
    goodcuts = {v: [all(v & block for block in part) for part in parts] for v in all_rows}
    hit = {v: [t & v == t for t in triples] for v in all_rows}
    tested = 0
    for rows in product(all_rows,repeat=k):
        ming = min(map(sum,zip(*(goodcuts[v] for v in rows))))
        raw = min(map(sum,zip(*(hit[v] for v in rows))))
        assert ming <= raw
        if all(reduce_and(rowset) for rowset in combinations(rows,4)):
            assert ming == raw
        tested += 1
    return tested


def reduce_and(xs):
    ans = xs[0]
    for x in xs[1:]:
        ans &= x
    return ans


def mass(counts, law):
    k = sum(counts)
    mult = factorial(k)//prod(factorial(c) for c in counts)
    return mult*prod(w**c for w,c in zip(law,counts))


def overlap(k):
    """Two triples share the first two taxa, with independent third columns."""
    ps = (F(1,3),F(2,5),F(3,4),F(3,4))
    law = [prod(p if v & (1<<i) else 1-p for i,p in enumerate(ps)) for v in range(16)]
    base = product_law(ps[:3])
    projected = projection(base,3)
    exact = Counter()
    for rows in product(range(16), repeat=k):
        t = [0]*8
        u = [0]*8
        for v in rows:
            t[v&7] += 1
            u[(v&3)|((v>>1)&4)] += 1
        if t == u:
            exact[tuple(t)] += prod(law[v] for v in rows)
    for t in compositions(k,8):
        q = mass(t,base)
        b = mass(projection(t,3),projected)
        assert exact[t] * b == q*q
    return len(exact)


if __name__ == '__main__':
    print(sum(cuts(n,k) for n,k in ((4,4),(5,3))), 'matrices verified against every four-way cut')
    print(overlap(3),'exact joint types verify the overlap identity by rational enumeration')
    for p in (0.1,0.3,0.5,0.9):
        base = product_law([p]*3)
        q = [x/(1-base[7]) for x in base[:7]]+[0]
        assert abs(objective(q,[p]*3,[1]*3) + log(1-p**3)/3) < 1e-12
    assert grid_rate([0.5]*3,[1]*3,7) - (-log(7/8)/3) < 1e-12
    naive = [0.003+60*log(.999),1.002+60*log(.991),2.001+60*log(.919),3+60*log(.271)]
    assert [v>0 for v in naive] == [False, True, False, False]
    assert .002-.0002*60 < 0 and 1.002-.008*60*log(10) < 0
    print('Homogeneous projection law and rare-stratum exponents verified')
