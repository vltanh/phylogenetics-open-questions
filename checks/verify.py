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


def main():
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
