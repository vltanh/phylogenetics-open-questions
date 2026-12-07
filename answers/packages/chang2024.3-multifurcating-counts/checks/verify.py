"""Independent enumeration of simple network DAGs without the home or generating-function construction."""
from fractions import Fraction
from itertools import combinations,permutations
from functools import cache
from count import count


@cache
def linear_extensions(masks):
    n=len(masks)
    @cache
    def continuations(done):
        if done==(1<<n)-1:
            return 1
        return sum(continuations(done|(1<<i)) for i,a in enumerate(masks)
                   if not (done>>i)&1 and a&~done==0)
    return continuations(0)


def direct(n,degrees,mixed=False,allowed=None,*,contracted=False):
    k=len(degrees)
    if n==1:
        return int(not k)
    total=Fraction()
    for t in range(1,n+sum(d-1 for d in degrees)):
        internal=t+k
        for retics in combinations(range(1,internal),k):
            for ds in set(permutations(degrees)):
                retic=dict(zip(retics,ds))
                target=[0]+[retic.get(i,1) for i in range(1,internal+n)]
                incoming=[0]*(internal+n)
                masks=[0]*internal
                def fill(i):
                    nonlocal total
                    if i==internal:
                        if incoming==target:
                            ways=linear_extensions(tuple(masks))
                            total+=Fraction(1,ways)
                        return
                    if incoming[i]!=target[i]:
                        return
                    # All leaves must eventually receive one edge; distinct donor vertices are mandatory.
                    possible=[j for j in range(i+1,len(target)) if incoming[j]<target[j]]
                    minimum=1 if i in retic else 2
                    # Every later internal needs at least 1 (retic) or 2 (tree) children.
                    future=sum(1 if j in retic else 2 for j in range(i+1,internal))
                    maximum=min(len(possible),sum(target)-sum(incoming)-future)
                    if i in retic and not mixed and not contracted:
                        maximum=min(maximum,1)
                    for d in range(minimum,maximum+1):
                        if allowed is not None and d>1 and d not in allowed:
                            continue
                        for children in combinations(possible,d):
                            if contracted and i in retic and d == 1 and children[0] < internal:
                                continue
                            if all(j in retic for j in children):
                                continue
                            for j in children:
                                incoming[j]+=1
                                if j<internal:
                                    masks[j]|=1<<i
                            fill(i+1)
                            for j in children:
                                incoming[j]-=1
                                if j<internal:
                                    masks[j]^=1<<i
                fill(0)
    assert total.denominator==1
    return int(total)


if __name__=='__main__':
    for n,ds in [(1,()),(2,()),(3,()),(4,()),(5,()),(2,(2,)),(2,(3,)),
                 (2,(4,)),(3,(2,)),(3,(3,)),(4,(2,)),(3,(2,2)),(3,(2,3))]:
        actual=(direct(n,ds),direct(n,ds,True))
        wanted=(count(n,ds),count(n,ds,True))
        assert actual==wanted,(n,ds,actual,wanted)
        print(n,ds,*actual)
    for U in [{2},{2,4}]:
        for n,ds in [(3,()),(4,()),(3,(2,)),(3,(3,)),(3,(2,2)),(3,(2,3))]:
            actual=tuple(direct(n,ds,m,U) for m in [False,True])
            wanted=tuple(count(n,ds,m,U) for m in [False,True])
            assert actual==wanted,(n,ds,U,actual,wanted)
            print(n,ds,'U=',sorted(U),*actual)
    for U in (None, {2}, {2,3,5}):
        for n,ds in [(2,(6,)), (3,(2,4)), (3,(3,3)), (4,(2,2))]:
            contracted = direct(n,ds,allowed=U,contracted=True)
            separated = count(n,ds,allowed=U)
            assert contracted == separated, (n,ds,U,contracted,separated)
    assert [count(n,()) for n in range(1,8)]==[1,1,4,26,236,2752,39208]
    print('Direct separated, mixed, and contracted counts and labelled hierarchies agree')
