"""Exact counts by the multivariate component generating function."""
from collections import Counter
from functools import cache
from itertools import combinations_with_replacement, product
from math import factorial,prod


@cache
def local(n,a,allowed=None):
    """n! [z^n y^a] F, by taking the component root and its home subtrees."""
    if n==0:
        return 0
    total=int(n==1 and not any(a))
    for root_marks in product(*[range(min(1,v)+1) for v in a]):
        rem=tuple(v-m for v,m in zip(a,root_marks))
        init=1 if any(root_marks) else 2
        for children in range(init,n+1):
            if allowed is None or children+sum(root_marks) in allowed:
                total+=set_children(n,rem,children,allowed)
    return total


@cache
def set_children(n,a,c,allowed=None):
    """Unordered nonempty-labelled children; distinguish the child carrying the least label."""
    from math import comb
    if c==0:
        return int(n==0 and not any(a))
    total=0
    for size in range(1,n-c+2):
        for b in product(*[range(v+1) for v in a]):
            other=tuple(v-w for v,w in zip(a,b))
            total+=comb(n-1,size-1)*local(size,b,allowed)*set_children(n-size,other,c-1,allowed)
    return total


def rows_for_degrees(degrees):
    k=len(degrees)
    columns=[]
    for j,d in enumerate(degrees,1):
        columns.append([Counter(parents) for parents in combinations_with_replacement(
            [i for i in range(k+1) if i!=j],d)])
    for cols in product(*columns):
        pending=set(range(1,k+1))
        while pending:
            ready={j for j in pending if pending.isdisjoint(cols[j-1])}
            if not ready:
                break
            pending-=ready
        if not pending:
            yield tuple(tuple(col[i] for col in cols) for i in range(k+1))


def count(n,degrees,mixed=False,allowed=None):
    """Labelled leaves, unlabelled retics. mixed=True also allows partial retic-child contractions."""
    if not all(d>=2 for d in degrees) or n<1:
        raise ValueError('require positive n and reticulation indegrees at least 2')
    if allowed is not None:
        allowed=frozenset(allowed)
        if 2 not in allowed or any(d<2 for d in allowed):
            raise ValueError('allowed branching degrees must contain 2 and exclude 0 and 1')
    if len(degrees)>=n:
        return 0
    from math import comb
    ans=0
    for rows in rows_for_degrees(tuple(degrees)):
        choices=[1]+[0]*n
        for i,a in enumerate(rows):
            next_counts=[0]*(n+1)
            for size in range(1,n+1):
                term=local(size,a,allowed)
                if mixed and i:
                    term=2*term-int(size==1 and not any(a))
                for already in range(n-size+1):
                    next_counts[already+size]+=comb(already+size,size)*choices[already]*term
            choices=next_counts
        ans+=choices[n]
    divisor=prod(factorial(m) for m in Counter(degrees).values())
    assert ans%divisor==0
    return ans//divisor
