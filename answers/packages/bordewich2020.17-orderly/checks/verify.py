"""Direct small checks. The independent formula refutations are in certify.py."""
import itertools as it
import random
from collections import Counter
from fractions import Fraction
from certify import cardinality
from pysat.solvers import Solver


def closed(n, family):
    full = (1<<n)-1
    normalize = lambda s: min(s, full^s)
    for a,b in it.combinations(family,2):
        c = [a&b, a&(full^b), (full^a)&b, (full^a)&(full^b)]
        if 0 in c:
            continue
        if all(normalize(x) in family for x in c):
            continue
        if normalize(c[0]|c[3]) not in family:
            return False
        for left,right in [(0,3),(1,2)]:
            other = [i for i in range(4) if i not in (left,right)]
            if c[left].bit_count()*c[right].bit_count() > c[other[0]].bit_count()*c[other[1]].bit_count():
                if normalize(c[left]) not in family or normalize(c[right]) not in family:
                    return False
    return True


def rank(n, family):
    rows = []
    for a in family:
        row = [Fraction((a>>x ^ a>>y)&1) for x,y in it.combinations(range(n),2)]
        for pivot, other in rows:
            coeff = row[pivot]
            row = [x - coeff*y for x,y in zip(row,other)]
        if any(row):
            pivot = next(j for j,v in enumerate(row) if v)
            rows.append((pivot,[v/row[pivot] for v in row]))
    return len(rows)


def circular_families(n):
    full = (1<<n)-1
    result = set()
    for tail in it.permutations(range(1,n)):
        order = (0,)+tail
        rows = set()
        for i in range(n):
            side=0
            for j in range(i,n):
                side |= 1<<order[j]
                if side != full:
                    rows.add(min(side,full^side))
        result.add(frozenset(rows))
    return result


def cube(h, weights):
    n=2**h
    def parity(s,t): return (s&t).bit_count()%2
    D = [sum(w*parity(s,t) for s,w in enumerate(weights,1)) for t in range(n)]
    cuts = [{x for x in range(n) if D[x^a]<D[x^b]} for a,b in it.permutations(range(n),2)]
    delta = [sum((0 in A)!=(y in A) for A in cuts) for y in range(n)]
    coords = [Fraction(-2*sum(v*(-1)**parity(s,t) for t,v in enumerate(delta)),n) for s in range(1,n)]
    assert min(coords)>=0
    assert delta == [sum(w*parity(s,t) for s,w in enumerate(coords,1)) for t in range(n)]


def boundary():
    """Classify every possible omitted split on a quartet by exact cut arithmetic."""
    taxa = range(4)
    pairs = list(it.combinations(taxa, 2))
    full = (1 << 4) - 1

    def mask(*side):
        s = sum(1 << x for x in side)
        return min(s, full ^ s)

    def cut(s, x, y):
        return ((s >> x) ^ (s >> y)) & 1

    circular = circular_families(4)
    for family in it.combinations(range(1, 8), 6):
        assert rank(4, family) == 6
        missing = next(iter(set(range(1, 8)) - set(family)))
        if missing.bit_count() == 2:
            assert frozenset(family) in circular
            continue
        assert frozenset(family) not in circular
        a = next(i for i in taxa if mask(i) == missing)
        for b, c, d in it.permutations(set(taxa) - {a}):
            omega = {mask(a, b): 3, mask(a, c): 1, mask(b, c): 1, mask(d): 1}
            assert omega.keys() <= set(family)
            D = [[sum(w * cut(s, x, y) for s, w in omega.items())
                  for y in taxa] for x in taxa]
            strict = Counter(mask(*(z for z in taxa if D[z][u] < D[z][v]))
                             for u, v in it.permutations(taxa, 2))
            assert strict == {mask(a): 1, mask(b): 1, mask(d): 2, mask(a, b): 8}
            coeff = {mask(c): -1, mask(d): 1, mask(a, b): 9,
                     mask(a, c): 1, mask(b, c): 1}
            for x, y in pairs:
                delta = sum(abs((D[x][u] < D[x][v]) - (D[y][u] < D[y][v]))
                            for u, v in it.permutations(taxa, 2))
                assert delta == sum(coeff.get(s, 0)*cut(s, x, y) for s in family)
            assert coeff[mask(c)] < 0


def main():
    boundary()
    n=5
    universe = range(1,1<<(n-1))
    circular = circular_families(n)
    counts = Counter()
    for M in it.combinations(universe,10):
        counts['five-taxon systems']+=1
        if closed(n,M) and rank(n,M)==10:
            counts['closed five-taxon bases']+=1
            assert frozenset(M) in circular
    assert counts['closed five-taxon bases']==len(circular)==12
    for size in range(2,9):
        variables=list(range(1,size+1))
        for k in range(1,size+1):
            with Solver(name='g4',bootstrap_with=cardinality(variables,k)) as solver:
                for bits in it.product([0,1],repeat=size):
                    assignment=[v if bit else -v for v,bit in zip(variables,bits)]
                    assert solver.solve(assumptions=assignment)==(sum(bits)==k)
                    counts['cardinality assignments']+=1
    for w in it.product(range(3),repeat=3):
        cube(2,w)
        counts['Walsh weights']+=1
    rng=random.Random(215)
    for h in [3,4]:
        for _ in range(36):
            cube(h,[rng.randrange(4) for _ in range(2**h-1)])
            counts['Walsh weights']+=1
    print(dict(counts))


if __name__=='__main__':
    main()
