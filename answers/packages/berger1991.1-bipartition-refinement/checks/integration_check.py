from fractions import Fraction
from itertools import permutations, combinations, product
from collections import Counter

def ordered_partitions(n):
    out=set()
    for p in permutations(range(n)):
        for cuts in range(1 << (n-1)):
            cols=[]; block=1 << p[0]
            for i in range(n-1):
                if cuts >> i & 1:
                    cols.append(block); block=0
                block |= 1 << p[i+1]
            cols.append(block); out.add(tuple(cols))
    return sorted(out)

def projection(a, mask):
    return tuple(c & mask for c in a if c & mask)

def moves(a, b, n=4):
    full=(1<<n)-1
    return any(projection(a,s)==projection(b,s) and
               projection(a,full^s)==projection(b,full^s)
               for s in range(1,full) if s&1)

def score(a,w):
    return sum(w[i,j] for c in a for i,j in combinations(range(4),2)
               if (c >> i)&1 and (c >> j)&1)

if __name__=='__main__':
    states=ordered_partitions(4); assert len(states)==75
    start=(3,12); reverse=(12,3); plateau={start,reverse}
    adjacent=[a for a in states if moves(start,a)]
    patterns={frozenset(a) for a in adjacent}
    assert len(adjacent)==27 and len(patterns)==13
    all_patterns={frozenset(a) for a in states}
    assert all_patterns-patterns=={frozenset((5,10)),frozenset((9,6))}
    pairs=list(combinations(range(4),2))
    w=dict(zip(pairs,[2,3,-4,-4,3,2]))
    assert score(start,w)==4
    assert max(score(a,w) for a in states)==6
    assert max(score(a,w) for a in adjacent if a not in plateau)==3
    for s in plateau:
        assert {a for a in states if moves(s,a) and score(a,w)>=score(s,w)}==plateau
    checked=0
    for values in product((-2,-1,0,1,2),repeat=6):
        a,b,c,d,e,f=values; w=dict(zip(pairs,values)); S=a+f
        bound=max(0,a,b,c,d,e,f,a+b+d,a+c+e,b+c+f,d+e+f,sum(values))
        observed=max(score(x,w) for x in adjacent if x not in plateau)
        assert bound==observed
        if S>bound:
            opt=max(score(x,w) for x in states)
            assert opt==max(S,b+e,c+d)
            assert opt<2*S
        checked+=1
    for n in (2,3,10,100,1000):
        # Strict trapping with optimum approaching twice the plateau reward.
        h=2-Fraction(1,n); w=dict(zip(pairs,[1,h,-4,-4,h,1]))
        assert max(score(x,w) for x in adjacent if x not in plateau)<2
        assert max(score(x,w) for x in states)==2*h
    print({'alignments':len(states),'neighbors':len(adjacent),'neighbor_partitions':len(patterns),
           'weight_cones_checked':checked,'example_local':4,'example_global':6,'exit_ceiling':3,
           'sharp_ratio_family':'local/optimal = 1/(2-1/n) -> 1/2'})
