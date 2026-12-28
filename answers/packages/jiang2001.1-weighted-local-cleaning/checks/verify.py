"""Exhaustive observation tables, NNI refinements, split families and short partitions."""
from itertools import combinations,product
from random import Random
from clean import calibrate,capacities,conflict_items,crossing,decode,demand,errors,indistinguishable,loads,threshold


def ref_code(mask,q):
    a=[v for v in q if (1<<v)&mask]
    if len(a)!=2:
        return None
    pair=a if q[0] in a else [v for v in q if v not in a]
    return q.index(next(x for x in pair if x!=q[0]))-1


def displayed(tree,n):
    found=set()
    def walk(t):
        if isinstance(t,int):
            return 1 << t
        mask=sum(walk(c) for c in t)
        if 1 < mask.bit_count() < n-1:
            found.add(mask if not mask&1 else mask^((1<<n)-1))
        return mask
    assert walk(tree)==(1<<n)-1
    return found


def checks():
    pair_tests=family_tests=tree_tests=partition_tests=0
    rng=Random(2001)
    for n in [4,5]:
        nominees=[s for s in range(0,1<<n,2) if 2<=s.bit_count()<=n-2]
        qs=list(combinations(range(n),4))
        for rep in range(5):
            weights={q:rng.randrange(1,5) if rep else 1 for q in qs if rep!=4 or rng.randrange(2)}
            rows=list(weights)
            tables=[dict(zip(rows,codes)) for codes in product(range(3),repeat=len(rows))]
            scores={s:[sum(weights[q] for q in rows if ref_code(s,q) is not None and table[q]!=ref_code(s,q)) for table in tables] for s in nominees}
            for s,t in combinations(nominees,2):
                if not crossing(s,t,n):
                    continue
                exact=min(max(a,b) for a,b in zip(scores[s],scores[t]))
                assert threshold(weights,n,s,t)==exact
                for bs,bt in product(range(4),repeat=2):
                    oracle=any(a<=bs and b<=bt for a,b in zip(scores[s],scores[t]))
                    assert indistinguishable(weights,n,s,t,bs,bt)==oracle
                    Q=indistinguishable(weights,n,s,t,bs,bt,witness=True)
                    assert (Q is not None)==oracle
                    if Q is not None:
                        assert errors(s,weights,Q)<=bs and errors(t,weights,Q)<=bt
                    pair_tests+=1
            for _ in range(10):
                budgets={s:rng.randrange(3) for s in rng.sample(nominees,min(4,len(nominees)))}
                bad=False
                for i,Q in enumerate(tables):
                    passing={s for s,b in budgets.items() if scores[s][i]<=b}
                    conflict=any(crossing(s,t,n) for s,t in combinations(passing,2))
                    bad|=conflict
                    if not conflict:
                        assert displayed(decode(n,weights,budgets,Q),n)==passing
                        tree_tests+=1
                assert (calibrate(n,weights,budgets) is None)==(not bad)
                family_tests+=1
    for k in range(1,6):
        for vals in product(range(1,5),repeat=k):
            vals=list(vals)
            a,b,c=0,1,2
            n=3+k
            large=set(range(3,n))
            # Rows consist of one vertex in each of the four cells.
            s,t=3,5
            W={tuple(sorted([a,b,c,d])):w for d,w in zip(sorted(large),vals)}
            expected=min(max(sub,total-sub) for total in [sum(vals)] for sub in
                         [sum(x for h,x in enumerate(vals) if bits & (1<<h)) for bits in range(1<<k)])
            assert threshold(W,n,s,t)==expected
            partition_tests+=1
    print(f"{pair_tests} pair/budget tests, {family_tests} family calibrations, {tree_tests} decoded trees, {partition_tests} partition reductions.")
if __name__=='__main__':
    checks()
