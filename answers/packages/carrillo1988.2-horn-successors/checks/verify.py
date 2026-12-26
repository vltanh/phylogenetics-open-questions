from functools import lru_cache
from itertools import combinations,product

from align import align, column_cost, successors


def brute(strings):
    k = len(strings)
    end = tuple(map(len,strings))
    @lru_cache(None)
    def solve(x):
        if x==end:
            return 0,{()}
        candidates = []
        for bits in product((False,True),repeat=k):
            if not any(bits) or any(b and p==n for b,p,n in zip(bits,x,end)):
                continue
            y=tuple(a+b for a,b in zip(x,bits))
            v, tails=solve(y)
            candidates.append((v+column_cost(strings,x,bits),bits,tails))
        low=min(v for v,_,_ in candidates)
        return low,{(mask,)+t for v,mask,ts in candidates if v==low for t in ts}
    return solve((0,)*k)


def main():
    pats=[(1,0),(0,1),(1,1)]
    n=0
    for permissions in product(range(8),repeat=3):
        bands={(i,j):{(0,0)}|{q for h,q in enumerate(pats) if mask>>h&1}
               for (i,j),mask in zip(combinations(range(3),2),permissions)}
        for limits in product(range(2),repeat=3):
            actual=list(successors((0,0,0),limits,bands))
            expected={m for m in product(range(2),repeat=3) if any(m)
                      and all(a<=b for a,b in zip(m,limits))
                      and all((m[i],m[j]) in B for (i,j),B in bands.items())}
            assert len(actual)==len(set(actual)) and set(actual)==expected
            n+=1
    count=0
    for k in range(1,4):
        for ss in product(['','0','1','01'],repeat=k):
            cost,paths=brute(ss)
            res=align(ss)
            assert (res.value,set(res.paths()))==(cost,paths)
            count+=1
    long=align(['0'*20]*30)
    assert len(long.cells)==21 and long.reachable_edges==20 and long.value==0
    print(f'{n} local band/endpoint systems, {count} complete optimal traceback graphs, and the 30-row diagonal passed.')


if __name__=='__main__':
    main()
