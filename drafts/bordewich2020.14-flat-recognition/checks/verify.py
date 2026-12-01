"""Check recognition against complete allowable-sequence enumeration."""
from itertools import combinations, permutations
from random import Random
from deficit import recognize_by_deficit
from recognize import recognize_by_order, recognize_by_circuits, signs_for_order


def systems(n):
    """Every initial permutation and every reduced sequence to its reversal."""
    full = 2**n - 1
    start = tuple(range(n))
    maxima = set()
    def prefixes(p):
        mask = 0
        result = set()
        for x in p[:-1]:
            mask |= 1 << x
            result.add(min(mask,full^mask))
        return result
    def grow(p,seen):
        if p == start[::-1]:
            maxima.add(frozenset(seen))
            return
        for j in range(n-1):
            if p[j] < p[j+1]:
                v=p[:j] + (p[j+1],p[j]) + p[j+2:]
                grow(v,seen | prefixes(v))
    grow(start,prefixes(start))
    out=set()
    for perm in permutations(start):
        def relabel(mask):
            v=sum(1<<perm[x] for x in start if mask & (1<<x))
            return min(v,full^v)
        for s in maxima:
            out.add(frozenset(map(relabel,s)))
    assert all(len(s) == n*(n-1)//2 for s in out)
    return out


def graph_separated(n, pairs):
    """Exact independent test for one separating permutation."""
    for order in permutations(range(n)):
        rank={x:i for i,x in enumerate(order)}
        intervals=[sorted((rank[x],rank[y])) for x,y in pairs]
        if all(set(a)&set(b) or hi<lo2 or hi2<lo
               for (i,a),(j,b) in combinations(enumerate(pairs),2)
               for (lo,hi),(lo2,hi2) in [(intervals[i],intervals[j])]):
            return True
    return False


def run():
    for n in (4,5):
        maxima=systems(n)
        universe=list(range(1,2**(n-1)))
        if n==4:
            inputs=[{s for j,s in enumerate(universe) if i & (1<<j)} for i in range(128)]
        else:
            rng=Random(44)
            inputs=[set(rng.sample(universe, rng.randrange(len(universe)+1))) for _ in range(120)]
            inputs+=list(maxima)
        yes=deficit_count=0
        for s in inputs:
            expect=any(s<=v for v in maxima)
            by_order=recognize_by_order(n,sorted(s))
            by_circuit=recognize_by_circuits(n,sorted(s))
            assert expect == (by_order is not None) == (by_circuit is not None),s
            if n==4 or len(s)>=n*(n-1)//2-2:
                assert expect == (recognize_by_deficit(n,s) is not None),s
                deficit_count+=1
            if by_order:
                o=by_order['order'];v=by_order['flips']
                rows=[a ^ ((2**n-1) if b else 0) for a,b in zip(sorted(s),v)]
                for a,b in combinations(rows,2):
                    seq=[bool(a & (1<<x)) for x in o if (a^b) & (1<<x)]
                    assert all(not (u==w!=v) for i,u in enumerate(seq) for j,v in enumerate(seq[i+1:],i+1) for w in seq[j+1:])
            yes+=expect
        print(f'n={n}: {len(maxima)} maximum systems. Both recognizers agreed with all {len(inputs)} oracle runs ({yes} flat). Deficit solver matched {deficit_count} calls.')
    edges=list(combinations(range(4),2))
    for mask in range(64):
        pairs=[e for i,e in enumerate(edges) if mask & (1<<i)]
        anchored=[(1<<4)|(1<<x)|(1<<y) for x,y in pairs]
        assert graph_separated(4,pairs) == (recognize_by_order(6,anchored) is not None)
    print('All 64 labelled graphs on four vertices matched the anchored split test.')
    # Unsigned and signed ABA data use distinct feasibility conditions.
    # Exhaust both parity choices for individual split pairs inside small cases.
    for n in (4,5):
        sets=list(range(1,2**(n-1)))
        order=tuple(range(n))
        for rows in combinations(sets,3):
            fit=signs_for_order(n,rows,order)
            possible=False
            for flips in range(8):
                signed=[s ^ ((2**n-1) if flips & (1<<i) else 0) for i,s in enumerate(rows)]
                if all(not any(bool(a & (1<<x))==bool(a & (1<<z))!=bool(a & (1<<y))
                               for x,y,z in combinations([x for x in order if (a^b)&(1<<x)],3))
                       for a,b in combinations(signed,2)):
                    possible=True
            assert (fit is not None)==possible
    print('Parity checks matched exhaustive signing on 490 three-split inputs.')


if __name__=='__main__':
    run()
