from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import combinations_with_replacement
from count import counts,extremizers


def partitions(n,start=1):
    if n==0:
        yield ()
    for j in range(start,n+1):
        for rest in partitions(n-j,j):
            yield (j,*rest)


@cache
def shapes(n):
    if n==1:
        return [()]
    trees=[]
    for sizes in partitions(n):
        if len(sizes)<2:continue
        forests=[()]
        for k,m in Counter(sizes).items():
            groups=list(combinations_with_replacement(shapes(k),m))
            forests=[p+q for p in forests for q in groups]
        trees.extend(tuple(sorted(f)) for f in forests)
    assert len(trees)==len(set(trees))
    return trees


@cache
def scores(t):
    if not t:return 1,0,Q(0),Q(0)
    subs=[scores(c) for c in t];n=sum(s[0] for s in subs)
    eligible=len(t)==2 and n>=4
    r=Q(max(s[0] for s in subs)-(n+1)//2,n-1-(n+1)//2) if eligible else 0
    corrected=r*Q(n-1,n) if n%2==0 else r
    return n,sum(s[1] for s in subs)+eligible,sum(s[2] for s in subs)+r,sum(s[3] for s in subs)+corrected


def verify():
    N=12
    rows=extremizers(250)
    e=counts("empty",N)
    for n in range(1,N+1):
        vals=[scores(t) for t in shapes(n)]
        assert e[n]==sum(k==0 for _,k,_,_ in vals)
        means=[(s/k,p/k) for _,k,s,p in vals if k] if n>=4 else [(0,0)]*len(vals)
        low=min(x for x,_ in means);high=max(x for x,_ in means)
        hi_prime=max(x for _,x in means)
        total=sum(s==0 for _,_,s,_ in vals)
        assert total==sum(p==0 for _,_,_,p in vals)
        assert rows[n-1]==(total,sum(x==low for x,_ in means),sum(x==high for x,_ in means),sum(x==hi_prime for _,x in means))
        assert rows[n-1][1]==sum(x==0 for _,x in means)
        if n in (4,6): assert hi_prime==({4:Q(3,4),6:Q(11,12)}[n])
        print(n,rows[n-1])
    print("arbitrary shapes through 12, all count sequences through 250")


if __name__=="__main__":verify()
