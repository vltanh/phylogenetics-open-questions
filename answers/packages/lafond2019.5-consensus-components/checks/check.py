"""Compare local dynamic programming to independent, unrestricted enumeration."""
from itertools import combinations, combinations_with_replacement
from random import Random
from solver import solve


def insert(tree, label):
    yield (tree,label)
    if isinstance(tree, tuple):
        left,right=tree
        for t in insert(left,label):
            yield t,right
        for t in insert(right,label):
            yield left,t


def binary_trees(n):
    pool=[1]
    for label in range(2,n):
        pool=[t for old in pool for t in insert(old,label)]
    return [(0,t) for t in pool]


def restrict(t, kept):
    if isinstance(t,int):
        return t if t in kept else None
    a,b=(restrict(x,kept) for x in t)
    return a if b is None else b if a is None else (a,b)


def code(tree, quad):
    reduced=restrict(tree,quad)
    def cherry(t):
        left,right=t
        if not isinstance(left,tuple) and not isinstance(right,tuple):
            return {left,right}
        return cherry(left if isinstance(left,tuple) else right)
    pair=cherry(reduced)
    fixed=pair if quad[0] in pair else set(quad)-pair
    return quad.index(next(v for v in fixed if v!=quad[0]))-1


def exhaustive(n, profiles):
    pool=binary_trees(n)
    quads=list(combinations(range(n),4))
    codes=[tuple(code(t,q) for q in quads) for t in pool]
    for profile in profiles:
        weights=[[0]*3 for _ in quads]
        for i in profile:
            for row,r in zip(weights,codes[i]):
                row[r]+=1
        def score(c):
            return sum(row[j] for j,row in zip(c,weights))
        scores=[score(c) for c in codes]
        opt=max(scores)
        ans=solve([pool[i] for i in profile])
        assert ans['score']==opt and ans['optima']==scores.count(opt)
        assert score([code(ans['tree'],q) for q in quads])==opt
    print(f'{n} taxa, {len(pool)} unrestricted candidate topologies, {len(profiles)} profiles')


def caterpillar(items):
    it=iter(items)
    t=next(it)
    for x in it:
        t=(t,x)
    return t


if __name__=='__main__':
    rng=Random(724)
    for n in (4,5):
        m=len(binary_trees(n))
        exhaustive(n,[p for k in (1,2,3) for p in combinations_with_replacement(range(m),k)])
    for n,repeats in ((6,75),(7,15)):
        m=len(binary_trees(n))
        exhaustive(n,[rng.choices(range(m),k=rng.randint(2,5)) for _ in range(repeats)])
    groups=[(3*i,3*i+1,3*i+2) for i in range(21)]
    first=caterpillar([((a,b),c) for a,b,c in groups])
    second=caterpillar([((a,c),b) for a,b,c in groups])
    result=solve([first,second])
    assert result['maximum_degree']==4 and result['optima']==2**21
    print('63 taxa, degree 4, 2097152 optima')
