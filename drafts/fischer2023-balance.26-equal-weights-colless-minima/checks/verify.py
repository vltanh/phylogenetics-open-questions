from fractions import Fraction as Q
from functools import cache
from minima import canonical,generate,minimize


@cache
def all_shapes(n):
    if n==1:return {((),Q())}
    return {(canonical(a,b),x+y+(Q(n-2*i,n-2) if n>2 else 0))
            for i in range(1,n//2+1) for a,x in all_shapes(i) for b,y in all_shapes(n-i)}


def is_power(n):
    return n>0 and n & (n-1)==0


def verify():
    N=512
    costs,counts,splits=minimize(N)
    for n in range(1,N+1):
        x=costs[n]
        if is_power(n):assert x==0 and counts[n]==1
        else:
            bound=Q(n,3*(n-2))
            assert x>=bound
            assert (x==bound)==(n%3==0 and is_power(n//3))
            if n%2:
                assert x>=1 and (x==1)==is_power(n-1)
            if x==bound or n%2 and x==1:assert counts[n]==1
        if n<=17:
            shapes=all_shapes(n);opt=min(y for _,y in shapes)
            winners={s for s,u in shapes if u==opt}
            gen=list(generate(n,splits))
            assert opt==x and set(gen)==winners and len(gen)==counts[n]==len(winners)
    assert splits[10]==[2,4] and counts[10]==2
    print("all binary unordered shapes and exact minimizing sets through 17; exact costs, counts and bounds through",N)
    for n in range(3,17):print(n,costs[n]/(n-2),counts[n],splits[n])


if __name__=="__main__":verify()
