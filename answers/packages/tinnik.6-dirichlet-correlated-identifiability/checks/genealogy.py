"""Enumerate all rooted quartet genealogies with a pure death transition matrix."""
from collections import defaultdict
from functools import cache
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, prod

from cf import validate


def allocation(gamma, rho, bits):
    """Exchangeable assignment mass from occupation counts."""
    if not bits:
        return F(1)
    if rho == 1:
        if len(set(bits)) > 1:
            return F(0)
        return gamma if bits[0] else 1 - gamma
    counts = bits.count(0), bits.count(1)
    numerator = prod((1-rho)*p + j*rho
                     for p, n in zip((1-gamma, gamma), counts)
                     for j in range(n))
    return numerator / prod(1-rho + j*rho for j in range(len(bits)))


@cache
def death(k, m, x):
    """Probability of m survivors from k, with edge survival x."""
    rates = [comb(i, 2) for i in range(m, k+1)]
    return prod(rates[1:]) * sum(
        x**r / prod(s-r for s in rates if s != r) for r in rates)


def canonical(forest):
    return tuple(sorted(forest, key=repr))


@cache
def histories(forest, x):
    """Keep rooted subtrees, including every merger above the first."""
    k = len(forest)
    if k < 2:
        return ((forest, F(1)),)
    states = {forest: F(1)}
    out = defaultdict(F)
    for m in range(k, 0, -1):
        keep = death(k, m, x)
        following = defaultdict(F)
        for roots, p in states.items():
            if keep:
                out[roots] += p * keep
            for u, v in combinations(roots, 2):
                merged = [r for r in roots if r not in (u, v)] + [(u, v)]
                following[canonical(merged)] += p / comb(m, 2)
        states = following
    assert sum(out.values()) == 1 and min(out.values()) >= 0
    return tuple(out.items())


def classify(tree):
    """An unrooted quartet is determined by a cherry in the full rooted tree."""
    left, right = tree
    if isinstance(left, tuple):
        return classify(left)
    if isinstance(right, tuple):
        return classify(right)
    return ((1, 2, 3).index(right) if left == 0 else
            (1, 2, 3).index(left) if right == 0 else
            (1, 2, 3).index(6-left-right))


def full_cf(data, correlations):
    parents, order, root, taxa, gammas = validate(data)
    masses = [F(0), F(0), F(0)]
    states = {tuple(sorted((v, i) for i, v in enumerate(taxa))): F(1)}
    for v in order:
        future = defaultdict(F)
        for state, p in states.items():
            forest = canonical(t for u, t in state if u == v)
            waiting = tuple((u, t) for u, t in state if u != v)
            if v == root:
                assert not waiting
                for (tree,), z in histories(forest, F(0)):
                    masses[classify(tree)] += p*z
                continue
            for bits in product(range(len(parents[v])), repeat=len(forest)):
                x = (allocation(gammas[v], F(correlations.get(v, 0)), bits)
                     if v in gammas else F(1))
                if not x:
                    continue
                transfers = []
                for i, (u, _, survival, _) in enumerate(parents[v]):
                    assigned = tuple(t for b, t in zip(bits, forest) if b == i)
                    transfers.append([(tuple((u, r) for r in roots), mass)
                                      for roots, mass in histories(assigned, survival)])
                for out in product(*transfers):
                    locs = waiting + sum((loc for loc, _ in out), ())
                    future[canonical(locs)] += p*x*prod(mass for _, mass in out)
        states = future
        if v != root:
            assert sum(states.values()) == 1
    assert sum(masses) == 1
    return tuple(masses)
