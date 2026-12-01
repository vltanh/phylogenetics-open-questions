"""Independent quartet calculations using only the standard library."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import lcm

PAIRS = ((0,1),(2,3),(0,2),(1,3),(0,3),(1,2))
INDEX = {tuple(sorted(pair)): i for i, pair in enumerate(PAIRS)}

def metric(d):
    for i,j,k in combinations(range(4), 3):
        a,b,c = [d[INDEX[e]] for e in ((i,j),(i,k),(j,k))]
        if 2*max(a,b,c) > a+b+c:
            return False
    return True

def reorder(d,p):
    return tuple(d[INDEX[tuple(sorted((p[i],p[j])))]] for i,j in PAIRS)

def sums(d):
    return (d[0]+d[1],d[2]+d[3],d[4]+d[5])

def paths(edges):
    a,b,c,d,e = edges
    return (a+b,c+d,a+c+e,b+d+e,a+d+e,b+c+e)

def oracle():
    # Test in the chamber A<=B<=C. Permuting taxon names covers all six orders.
    metrics = count = 0
    competitors = {reorder(paths(edges),p) for edges in product((0,4,8),repeat=5)
                   for p in ((0,1,2,3),(0,2,1,3),(0,3,1,2))}
    for d in product(range(1,6),repeat=6):
        if not metric(d):
            continue
        a,b,c = sums(d)
        if not a <= b <= c:
            continue
        metrics += 1
        v = [4*x for x in d]
        gap = c-b
        f = [v[0],v[1],v[2]+gap,v[3]+gap,v[4]-gap,v[5]-gap]
        # Recover the four pendant lengths from ordinary three-point formulas in f.
        left = F(f[0]+f[2]-f[5],2)
        right = F(f[1]+f[2]-f[4],2)
        edges = (left,f[0]-left,right,f[1]-right,f[2]-left-right)
        assert min(edges) >= 0 and paths(edges) == tuple(f)
        assert not a<b or edges[-1]>0
        # Compare every Ky Fan norm against grid competitors for a reproducible subset.
        if metrics % 17 == 0:
            for t in competitors:
                error = sorted((abs(x-y) for x,y in zip(v,t)),reverse=True)
                totals = [sum(error[:k]) for k in range(1,7)]
                assert all(y>=min(k,4)*gap for k,y in enumerate(totals,1))
                if a<b and not sums(t)[0]<sums(t)[1]==sums(t)[2]:
                    assert all(y>min(k,4)*gap for k,y in enumerate(totals,1))
                count += 1
    return metrics,count

def binary_sites():
    # Condition on the root and the five actual independent edge flips.
    # Marginalize the resulting six random bits to an observed site pattern.
    patterns = Counter()
    for bits in product((0,1),repeat=6):
        root,fa,fb,fe,fc,fd = bits
        prob = F(1,2)
        for flip,n in zip(bits[1:],(3,1,1,3,1)):
            prob *= F(n if flip else 8-n,8)
        child = root ^ fe
        patterns[root^fa,root^fb,child^fc,child^fd] += prob
    length = lcm(*(p.denominator for p in patterns.values()))
    counts = {pattern:int(prob*length) for pattern,prob in patterns.items()}
    assert sum(counts.values()) == length
    d = tuple(sum(F(n,length) for state,n in counts.items() if state[i]!=state[j]) for i,j in PAIRS)
    assert tuple(128*x for x in sums(d)) == (104,98,110) and metric(d)
    return length

if __name__ == '__main__':
    n, comparisons = oracle()
    print(f'{n} integer metrics in the ordered chamber; {comparisons} competitor comparisons across six Ky Fan norms.')
    print(f'Exact finite binary alignment of {binary_sites()} sites yields pairing sums (104,98,110)/128.')
