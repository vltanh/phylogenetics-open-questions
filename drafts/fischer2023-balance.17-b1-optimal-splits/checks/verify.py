from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import combinations_with_replacement
from count import counts,splits,tail


def parts(n,minimum=1):
    if n==0:yield ()
    for i in range(minimum,n+1):
        for x in parts(n-i,i):yield (i,*x)


@cache
def shapes(n,binary):
    if n==1:return [()]
    result=[]
    for partition in parts(n):
        if len(partition)<2 or binary and len(partition)!=2:continue
        rows=[()]
        for i,m in Counter(partition).items():
            choices=list(combinations_with_replacement(shapes(i,binary),m))
            rows=[a+b for a in rows for b in choices]
        result.extend(tuple(sorted(a)) for a in rows)
    return result


@cache
def measure(t):
    if not t:return 1,0,Q(),(),True
    data=[measure(c) for c in t];n=sum(x[0] for x in data);h=1+max(x[1] for x in data)
    hist=tuple(sorted([h]+[k for x in data for k in x[3]]))
    children=tuple(sorted(x[0] for x in data))
    valid=len(t)==2 and all(x[4] for x in data) and children in splits(n)
    return n,h,sum(x[2] for x in data)+Q(1,h),hist,valid


def verify():
    m=counts(2048)
    for binary,limit in ((False,12),(True,17)):
        for n in range(1,limit+1):
            rows=[measure(t) for t in shapes(n,binary)]
            values=[s-(Q(1,h) if h else 0) for _,h,s,_,_ in rows]
            top=max(values)
            assert sum(v==top for v in values)==m[n]
            for v,(_,h,s,hist,valid) in zip(values,rows):
                assert valid==(v==top)
                if valid:assert all(sum(j>=k for j in hist)==tail(n,k) for k in range(1,h+2))
    for n in range(2,2049):
        h=(n-1).bit_length()-1;t=n-1-(1<<h);q=h-t.bit_count()
        ps=list(splits(n))
        assert len(ps)==len(set(ps))==(1<<max(0,q-1))
        if n%2==0:assert m[n]==m[n//2]
        assert (m[n]==1)==any(n==(1<<h)-(1<<i) for h in range(1,n.bit_length()+2) for i in range(h))
    print("arbitrary shapes through 12, binary through 17, exact masks/counts through 2048")
    print(m[1:33])


if __name__=="__main__":verify()
