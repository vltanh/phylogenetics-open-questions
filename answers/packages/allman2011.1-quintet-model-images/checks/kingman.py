"""Independent finite Kingman merger-history oracle; no forward formula calls."""
from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from model import SHAPES,TOPOLOGIES,canonical

def rate(k):return k*(k-1)//2

@lru_cache(None)
def mask(t):return 1<<t if isinstance(t,int) else mask(t[0])|mask(t[1])

@lru_cache(None)
def mergers(forest):
    out=[]
    for i,j in combinations(range(len(forest)),2):
        t=canonical((forest[i],forest[j]))
        out.append(tuple(sorted((t,)+tuple(v for k,v in enumerate(forest) if k not in (i,j)),key=repr)))
    return tuple(out)

@lru_cache(None)
def sequence_weight(k,r,q):
    answer=F(0)
    rates=[rate(k-i) for i in range(r+1)]
    for i,a in enumerate(rates):
        den=1
        for j,b in enumerate(rates):
            if j!=i:den*=b-a
        answer+=q**a/den
    return answer

@lru_cache(None)
def evolve(forest,q):
    states={forest:1};out=defaultdict(F);k=len(forest)
    for r in range(k):
        coefficient=sequence_weight(k,r,q)
        assert coefficient>=0
        if coefficient:
            for state,multiplicity in states.items():out[state]+=multiplicity*coefficient
        new=defaultdict(int)
        for state,multiplicity in states.items():
            for nxt in mergers(state):new[nxt]+=multiplicity
        states=new
    assert sum(out.values())==1
    return tuple(out.items())

def internal_masks(t):
    if isinstance(t,int):return ()
    return (mask(t),)+internal_masks(t[0])+internal_masks(t[1])

def edges(tree):
    """Internal clades below the root, keyed by their leaf masks."""
    def visit(t):
        if isinstance(t, int):
            if t < 0:
                raise ValueError("use nonnegative integer labels")
            return 1 << t, []
        left, a = visit(t[0])
        right, b = visit(t[1])
        if left & right:
            raise ValueError("leaf labels must be distinct")
        return left | right, a + b + [left | right]

    _, clades = visit(tree)
    if len(clades) < 2:
        raise ValueError("use a binary tree on at least three taxa")
    return tuple(clades[:-1])


def splits(tree, taxa):
    """Restrict an unrooted topology to the selected mask and suppress degree two."""
    result = set()
    for m in internal_masks(tree):
        left = m & taxa
        right = taxa ^ left
        if min(left.bit_count(), right.bit_count()) >= 2:
            result.add(min((left, right), key=lambda v: (v.bit_count(), v)))
    assert len(result) == taxa.bit_count() - 3
    return tuple(sorted(result))


def distribution(tree, factors, taxa=None):
    clades = edges(tree)
    if set(clades) != set(factors):
        raise ValueError("supply one survival factor per internal edge")
    edge = {m: F(factors[m]) for m in clades}
    if not all(0 <= q <= 1 for q in edge.values()):
        raise ValueError("survival factors must lie in [0,1]")
    if taxa is None:
        taxa = mask(tree)
    if taxa.bit_count() < 3 or taxa & mask(tree) != taxa:
        raise ValueError("select at least three leaves of the tree")

    def visit(t):
        if isinstance(t, int):
            return {(t,): F(1)}
        out = defaultdict(F)
        left, right = visit(t[0]), visit(t[1])
        for a, pa in left.items():
            for b, pb in right.items():
                forest = tuple(sorted(a + b, key=repr))
                for state, p in evolve(forest, edge.get(mask(t), F(0))):
                    out[state] += pa * pb * p
        return out

    out = defaultdict(F)
    for (rooted,), p in visit(tree).items():
        out[splits(rooted, taxa)] += p
    assert sum(out.values()) == 1
    return dict(out)


def gene_law(shape, x, y, z):
    tree = SHAPES[shape]
    out = distribution(tree, dict(zip(edges(tree), (x, y, z))))
    return tuple(out.get(pair, F(0)) for pair in TOPOLOGIES)


def invariant_basis(tree, degree):
    """Return split keys, observable monomials and a rational basis in that order."""
    from itertools import combinations_with_replacement
    from math import prod
    from sympy import Matrix, prime
    if degree < 0:
        raise ValueError("degree must be nonnegative")
    clades = edges(tree)

    def sumset_size(m):
        rates = [rate(k) for k in range(1, m.bit_count() + 1)]
        totals = {0}
        for _ in range(degree):
            totals = {x + y for x in totals for y in rates}
        return len(totals)

    count = prod(map(sumset_size, clades))
    primes = [int(prime(i + 1)) for i in range(len(clades))]
    rows = []
    for i in range(1, count + 1):
        law = distribution(tree, {m: F(1, p**i) for m, p in zip(clades, primes)})
        if i == 1:
            keys = tuple(sorted(law))
            columns = [c for k in range(degree + 1)
                       for c in combinations_with_replacement(range(len(keys)), k)]
        assert set(keys) == law.keys()
        rows.append([prod(law[keys[j]] for j in c) for c in columns])
    return keys, columns, Matrix(rows).nullspace()
