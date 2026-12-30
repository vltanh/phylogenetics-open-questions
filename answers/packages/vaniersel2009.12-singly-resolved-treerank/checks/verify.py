from collections import Counter
from itertools import combinations,permutations,product
from density import random_table,Triplets
from four_oracle import four_profiles

def exact_sn(n,obs):
    X=set(range(n))
    for k in range(2,n):
        for group in combinations(X,k):
            G=set(group)
            if all(len({a,b,c}&G)!=2 or c not in G for a,b,c in obs):
                return False
    return True

def trees(S):
    if len(S)==1:
        yield min(S)
        return
    for k in range(1,len(S)):
        for rest in combinations(sorted(S-{min(S)}),k-1):
            A={min(S),*rest}
            for u in trees(A):
                for v in trees(S-A):
                    yield u,v

def rooted_profile(t):
    def walk(u):
        if isinstance(u,int):
            return {u},[]
        a,aa=walk(u[0])
        b,bb=walk(u[1])
        return a|b,aa+bb+[a,b]
    X,clades=walk(t)
    return frozenset((a,b,c) for C in clades for a,b in combinations(sorted(C),2) for c in X-C)

def run():
    masks=four_profiles()
    triples=list(combinations(range(4),3)); comparison=Counter()
    for choice in product(range(3),repeat=4):
        mask=sum(1<<(3*i+c) for i,c in enumerate(choice))
        obs=[(*[x for x in t if x!=t[j]],t[j]) for t,j in zip(triples,choice)]
        T=Triplets(4,obs)
        opt=min((r for M,r in masks.items() if M&mask==mask),default=3)
        dp=T.deletion_bound()
        assert T.prime()==exact_sn(4,obs)
        assert dp<=opt and T.intersection_bound(1)[0]<=dp
        assert (T.reflecting_tree() is not None)==(opt==0)
        comparison[dp,opt]+=1
    print("81 four-taxon tables: (paid deletions, exact rank)",dict(sorted(comparison.items())))
    for n in (3,4,5):
        X=set(range(n))
        expected={rooted_profile(t) for t in trees(X)}
        cells=list(combinations(X,3))
        total=0
        for out in product(*cells):
            obs=frozenset((*sorted(set(t)-{z}),z) for t,z in zip(cells,out))
            T=Triplets(n,obs)
            tree=T.reflecting_tree()
            assert (tree is not None)==(obs in expected)
            if tree is not None:
                assert rooted_profile(tree)==obs
            assert T.prime()==exact_sn(n,obs)
            total+=1
        print(n,total,"reflection and primeness tests")
    for n in [12,18,30,48,64]:
        T=random_table(n,20261201)
        assert T.prime()
        print(n,T.intersection_bound(1),T.intersection_bound(2),T.deletion_bound() if n<=12 else "skipped")
if __name__=='__main__':
    run()
