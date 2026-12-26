from collections import Counter, defaultdict
from fractions import Fraction
from math import comb
from functools import lru_cache

@lru_cache(None)
def recurrence(h):
    if h == 0:
        return {1: 1}
    old = recurrence(h-1)
    out = Counter({1: 2})
    for n, x in old.items():
        out[2*n] += x
        for m, y in old.items():
            out[n+m] += x*y
    assert all(c % 2 == 0 for c in out.values())
    return {n: c//2 for n,c in out.items()}

@lru_cache(None)
def shapes(h):
    if h == 0:
        return ('L',)
    prev = sorted(shapes(h-1))
    return tuple(['L'] + ['('+a+b+')' for i,a in enumerate(prev) for b in prev[i:]])

@lru_cache(None)
def expansions(m):
    if not m:
        return (((), 0, Fraction(1)),)
    out=[]
    for a in range(m[0]+1):
        for b in range(m[0]-a+1):
            c=m[0]-a-b
            w=Fraction(comb(m[0],a)*comb(m[0]-a,b),2**(b+c))
            for rest,e,q in expansions(m[1:]):
                out.append((((b,c),)+rest,a+2*e,w*q))
    return tuple(out)

def array_count(h):
    # Aggregate the explicit finite array sum by frontier and exponent.
    states={((1,),0): Fraction(1)}
    for ell in range(h):
        new=defaultdict(Fraction)
        for (m,e),v in states.items():
            for bc,inc,w in expansions(m):
                next_m=[0]*(len(m)+1)
                for j,(b,c) in enumerate(bc):
                    next_m[j]+=2*b
                    next_m[j+1]+=c
                new[tuple(next_m),e+inc]+=v*w
        states=new
    out=defaultdict(Fraction)
    for (m,e),w in states.items():
        out[e+sum(2**j*v for j,v in enumerate(m))]+=w
    return dict(out)

if __name__=='__main__':
    total=0
    for h in range(6):
        actual=array_count(h)
        expected=recurrence(h)
        direct=dict(Counter(t.count('L') for t in shapes(h)))
        assert actual == expected == direct, (h,actual,expected,direct)
        if h>=2:
            assert [actual[2**h-d] for d in range(4)] == [1,1,h-1,1+comb(h-1,2)]
        total+=len(expected)
        print(f'h={h}: {len(expected)} coefficients; {len(shapes(h))} shapes')
    print(f'All {total} coefficients match both independent counts.')
