"""Independent enumeration of simple network DAGs without the home or generating-function construction."""
from fractions import Fraction
from itertools import combinations
from functools import cache
from count import counts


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


def direct(n,k):
    degrees=(2,)*k
    if n==1:
        return int(not k)
    total=Fraction()
    for t in range(1,n+sum(d-1 for d in degrees)):
        internal=t+k
        for retics in combinations(range(1,internal),k):
            retic=dict(zip(retics,degrees))
            target=[0]+[retic.get(i,1) for i in range(1,internal+n)]
            incoming=[0]*(internal+n)
            masks=[0]*internal
            def fill(i):
                nonlocal total
                if i==internal:
                    # Two internally tree-only downward paths to each reticulation
                    # exist iff its parents have a common upstream tree ancestor.
                    def ancestors(parent):
                        seen=set()
                        while parent not in retic:
                            seen.add(parent)
                            if not masks[parent]:
                                break
                            parent=masks[parent].bit_length()-1
                        return seen
                    def galled(v):
                        parents=[p for p in range(v) if masks[v]&(1<<p)]
                        return bool(ancestors(parents[0])&ancestors(parents[1]))
                    if incoming==target and all(galled(v) for v in retics):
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
                maximum=min(maximum,minimum)
                for d in range(minimum,maximum+1):
                    for children in combinations(possible,d):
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
    table=counts(10)
    published=[1,3,48,1611,87660,6891615,734112540,101717195895,
               17813516259420,3857230509496875]
    assert [sum(row) for row in table[1:]]==published
    for n in range(1,5):
        for k in range(n):
            actual=direct(n,k)
            assert actual==table[n][k],(n,k,actual,table[n][k])
        print(n,table[n],sum(table[n]))
    print('All ten published totals and all ten DAG cells on up to four taxa agree.')
