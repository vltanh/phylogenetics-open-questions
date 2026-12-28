from collections import Counter
from itertools import combinations,product
from random import Random

from search import certificate, columns, insert, internal, locations, minimum_and_count, quartet, roots, search, trees, unit, witness


def main():
    four=tuple(combinations(range(4),3))
    private={tuple(quartet(t,(*u,4)) for u in four) for t in trees(5)}
    radius=Counter(min(sum(x!=y for x,y in zip(word,row)) for row in private)
                   for word in product(range(3),repeat=4))
    assert len(private)==15 and radius=={0:15,1:60,2:6}
    print('Distances of the 81 private patterns:',dict(sorted(radius.items())))
    rng=Random(4801)
    trials=0
    total0=total1=0
    N=7
    full=trees(N)
    qs=list(combinations(range(N),4))
    for i in range(18):
        data={q:(unit(rng.randrange(3)) if i<10 else tuple(rng.randrange(5) for _ in range(3))) for q in qs}
        costs=[internal(t,data) for t in full]
        k=min(costs)+(i%3)-1
        expected={t for t,c in zip(full,costs) if c<=k}
        baseline,n0=search(N,data,k,False)
        pruned,n1=search(N,data,k,True)
        assert set(baseline)==set(pruned)==expected and n1<=n0
        total0+=n0
        total1+=n1
        for t in roots():
            minimum,count=minimum_and_count(t,N,data)
            vals=[]
            def extend(tree,x):
                if x==N:
                    vals.append(sum(data[q][quartet(tree,q)] for q in qs if sum(z<4 for z in q)>=3))
                    return
                for p in locations(tree):
                    extend(insert(tree,p,x),x+1)
            extend(t,4)
            assert (minimum,count)==(min(vals),vals.count(min(vals)))
            for p in locations(t):
                assert certificate(t,N,data)<=certificate(insert(t,p,4),N,data)
        trials+=1
    print(f'{trials} seven-leaf complete tables: baseline {total0}, lookahead {total1} tested prefixes.')
    for t in range(1,6):
        data=witness(t)
        no,n0=search(t+4,data,2*t-1,False)
        still_no,n1=search(t+4,data,2*t-1,True)
        assert not no and not still_no and n1==3
        print(f'{t} outsiders, budget {2*t-1}, prefix counts {n0} and {n1}.')


if __name__=='__main__':
    main()
