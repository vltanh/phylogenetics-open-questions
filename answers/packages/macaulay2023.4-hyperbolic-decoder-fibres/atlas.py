"""Exact tests on positive rational exp(distance) coordinates, using the standard library."""
from fractions import Fraction as F
from itertools import combinations
from math import gcd, lcm, prod


def coordinates(n):
    if n < 3:
        raise ValueError("an unrooted NJ tree needs at least three taxa")
    return tuple(combinations(range(n), 2))


def spectrum_rank(matrix):
    """Return PSD rank by exact Schur complements; return None if not PSD."""
    rank = 0
    a = [[F(x) for x in row] for row in matrix]
    while a:
        if any(a[i][i] < 0 for i in range(len(a))):
            return None
        k = next((i for i in range(len(a)) if a[i][i] > 0), None)
        if k is None:
            return None if any(any(row) for row in a) else rank
        keep = [i for i in range(len(a)) if i != k]
        pivot = a[k][k]
        a = [[a[i][j]-a[i][k]*a[k][j]/pivot for j in keep] for i in keep]
        rank += 1
    return rank


def _values(n, values):
    values = tuple(F(x) for x in values)
    if len(values) != len(coordinates(n)) or any(x < 1 for x in values):
        raise ValueError("supply one exp(distance) >= 1 for each unordered pair")
    return values


def realization_rank(n, values):
    """Least hyperbolic dimension, or None if these distances are impossible."""
    values = _values(n, values)
    gram = [[F(1) for _ in range(n)] for _ in range(n)]
    for (i, j), x in zip(coordinates(n), values):
        gram[i][j] = gram[j][i] = (x+1/x)/2
    return spectrum_rank([[gram[i][0]*gram[j][0]-gram[i][j]
                           for j in range(1, n)] for i in range(1, n)])


class Form(tuple):
    def __add__(self, other):
        if other == 0:
            return self
        return Form(x+y for x,y in zip(self,other))

    def __radd__(self, other):
        return self + other

    def __neg__(self):
        return Form(-x for x in self)

    def __sub__(self, other):
        return self + -other

    def __rmul__(self, factor):
        return Form(factor*x for x in self)

    def __truediv__(self, divisor):
        return F(1,divisor)*self

    def exponent(self, values):
        """Return product and positive denominator so exp(form) = product^(1/den)."""
        den = lcm(*(x.denominator for x in self))
        return prod(v**int(c*den) for v,c in zip(values,self)), den

    def sign(self, values):
        v, _ = self.exponent(values)
        return (v > 1) - (v < 1)

    def exponents(self):
        """Primitive integer comparison rows for the two sides of the monomial test."""
        den = lcm(*(x.denominator for x in self))
        coeff = [int(c*den) for c in self]
        common = gcd(*coeff) or 1
        return tuple(max(0,c//common) for c in coeff), tuple(max(0,-c//common) for c in coeff)


def split(side, all_taxa):
    side, complement = tuple(sorted(side)), tuple(sorted(all_taxa-side))
    return min((side,complement), key=lambda group: (len(group),group))


def compile_trace(n, trace, lex=False):
    """Return the score halfspaces (strict flag, form) and all unmodified edge lengths.

    Taxa are numbered 0 through n-1. At step j the merged cluster receives ID n+j.
    The three-cluster output is reconstructed with the usual tripod equations.
    """
    edges = coordinates(n)
    trace = tuple(trace)
    if len(trace) != n-3:
        raise ValueError("a complete trace has n-3 joins")
    zero = Form(F(0) for _ in edges)
    table = {(i,i):zero for i in range(n)}
    for k,(a,b) in enumerate(edges):
        table[a,b] = table[b,a] = Form(F(i == k) for i in range(len(edges)))
    clusters = {i:frozenset([i]) for i in range(n)}
    all_taxa = frozenset(clusters)
    guards, lengths = [], {}
    for j,pair in enumerate(trace):
        a,b = pair
        live = sorted(clusters)
        candidates = tuple(combinations(live,2))
        if pair not in candidates:
            raise ValueError(f"illegal cherry {pair} at step {j}")
        m = len(live)
        rows = {i:sum((table[i,k] for k in live),zero) for i in live}
        scores = {(i,k):(m-2)*table[i,k]-rows[i]-rows[k] for i,k in candidates}
        guards.extend((lex and other < pair, scores[other]-scores[pair]) for other in candidates)
        for i,k in ((a,b),(b,a)):
            lengths[split(clusters[i],all_taxa)] = (table[i,k]+(rows[i]-rows[k])/(m-2))/2
        u = n+j
        clusters[u] = clusters.pop(a) | clusters.pop(b)
        table[u,u] = zero
        for k in clusters.keys()-{u}:
            table[k,u] = table[u,k] = (table[a,k]+table[b,k]-table[a,b])/2
    for i in clusters:
        j,k = clusters.keys()-{i}
        lengths[split(clusters[i],all_taxa)] = (table[i,j]+table[i,k]-table[j,k])/2
    return guards,lengths


def candidates(n, target=None):
    """Enumerate all cherry traces, optionally pruning to a specified set of internal splits."""
    all_taxa = frozenset(range(n))
    def visit(clusters, trace):
        if len(clusters) == 3:
            yield tuple(trace)
            return
        for a,b in combinations(sorted(clusters),2):
            side = clusters[a] | clusters[b]
            if target is not None and split(side,all_taxa) not in target:
                continue
            children = {k:v for k,v in clusters.items() if k not in (a,b)}
            children[n+len(trace)] = side
            yield from visit(children,trace+[(a,b)])
    yield from visit({i:frozenset([i]) for i in all_taxa},[])


def fibre(n, dimension, values, target=None, exp_lengths=None, lex=False):
    """Yield all legal traces decoding the query, optionally with exact exp(edge lengths).

    target contains the n-3 canonical internal splits only. exp_lengths, when
    given, maps *every* canonical edge split (including pendants) to exp(length).
    """
    if dimension < 0:
        raise ValueError("dimension must be nonnegative")
    values = _values(n,values)
    rank = realization_rank(n,values)
    if rank is None or rank > dimension:
        return
    if target is not None and len(target) != n-3:
        raise ValueError("specify n-3 different internal splits")
    for tr in candidates(n,target):
        guards,lengths = compile_trace(n,tr,lex)
        if any(h.sign(values) < int(strict) for strict,h in guards):
            continue
        if exp_lengths is not None:
            if lengths.keys() != exp_lengths.keys():
                continue
            def agrees(edge, form):
                value,den = form.exponent(values)
                wanted = F(exp_lengths[edge])
                return wanted > 0 and value == wanted**den
            if not all(agrees(edge,form) for edge,form in lengths.items()):
                continue
        yield tr


def canonical(n, values, permutations):
    """Orbit key for a specified finite group of permitted label permutations."""
    values = _values(n,values)
    entries = dict(zip(coordinates(n),values))
    def signature(p):
        if sorted(p) != list(range(n)):
            raise ValueError("expected a permutation of the taxa")
        return tuple(entries[tuple(sorted((p[i],p[j])))] for i,j in coordinates(n))
    return min(signature(p) for p in permutations)
