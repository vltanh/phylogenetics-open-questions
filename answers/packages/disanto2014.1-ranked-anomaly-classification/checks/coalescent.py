"""Exact common-clock ranked MSC likelihood, adapted from the independent
checker in degnan2015.2-ranked-wicked-forests (PR #35).
No input probability tables are assumed. Standard-library arithmetic only.
"""
from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, prod

def lineages(ranking, n):
    current = [1 << i for i in range(n)]
    result = [current[:]]
    for clade in ranking:
        children = [a for a in current if a & clade == a]
        assert len(children) == 2 and children[0] | children[1] == clade
        current = [a for a in current if a not in children] + [clade]
        result.append(current[:])
    return result

def rankings(n):
    if n == 0:
        return []
    def walk(current, prefix):
        if len(current) == 1:
            yield tuple(prefix)
            return
        for a, b in combinations(current, 2):
            yield from walk([c for c in current if c not in (a,b)] + [a|b],
                            prefix + [a|b])
    return list(walk([1 << i for i in range(n)], []))

def polynomial(species, gene, n):
    """Finite spectral formula, in x_e = exp(-interval_e)."""
    count = max(n-2, 0)
    ss, gs = lineages(species, n), lineages(gene, n)
    state = [{} for _ in range(n)]
    state[0][(0,)*count] = F(1)
    for e in range(count):
        populations = ss[e+1]
        rates, can_merge = [], []
        for j, current in enumerate(gs):
            amounts = [sum(a & b == a for a in current) for b in populations]
            valid = sum(amounts) == len(current)
            rates.append(sum(comb(k,2) for k in amounts) if valid else None)
            can_merge.append(valid and j < n-1 and
                             any(gene[j] & b == gene[j] for b in populations))
        updated = [defaultdict(F) for _ in range(n)]
        for j in range(n):
            if not state[j] or rates[j] is None:
                continue
            for k in range(j,n):
                if k > j and not can_merge[k-1]:
                    break
                path = rates[j:k+1]
                assert len(path) == len(set(path)), 'Repeated holding rates'
                for q in path:
                    coefficient = F(1, prod(r-q for r in path if r != q))
                    for powers, weight in state[j].items():
                        powers = list(powers)
                        powers[e] += q
                        updated[k][tuple(powers)] += weight * coefficient
        state = updated
    result = defaultdict(F)
    for j in range(n):
        root_weight = F(1, prod(comb(k,2) for k in range(2,n-j+1)))
        for powers, weight in state[j].items():
            result[powers] += root_weight * weight
    return {p:c for p,c in result.items() if c}

def add(p,q,scale=F(1)):
    r=defaultdict(F,p)
    for a,c in q.items():r[a]+=scale*c
    return {a:c for a,c in r.items() if c}

def evaluate(p,x):
    return sum(c*prod(t**e for t,e in zip(x,powers)) for powers,c in p.items())

