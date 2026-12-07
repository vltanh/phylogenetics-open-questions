from hidden import recover, simple_optimum
from itertools import product
from reduce import hybrid, shared_proper, triplets
from verify import trees
from collections import defaultdict
for n in (3,4,5):
    shapes=list(trees(set(range(n))))
    sample=shapes if n<=4 else shapes[::8]
    seen={}
    for a,b in product(sample,sample):
        t=frozenset(triplets(a)|triplets(b))
        if t in seen: continue
        if shared_proper(a,b):
            continue
        h,pair=simple_optimum(set(range(n)),t)
        assert triplets(pair[0])|triplets(pair[1]) == t and h==hybrid(a,b)
        d=len(t)-n*(n-1)*(n-2)//6
        assert d>=n-2
        seen[t]=h
    print(n,len(seen),'prime hidden profiles')
from itertools import combinations
X=set(range(4))
cells=[[tuple(sorted(set(group)-{x}))+ (x,) for x in group] for group in combinations(X,3)]
expected={frozenset(triplets(a)|triplets(b)) for a,b in product(trees(X),trees(X))}
count=0
for masks in product(range(1,8),repeat=4):
    t=frozenset(z for mask,cell in zip(masks,cells) for k,z in enumerate(cell) if mask>>k&1)
    pair=recover(X,t)
    assert (pair is not None) == (t in expected)
    count+=1
print(count,'dense four-taxon recognition instances')
