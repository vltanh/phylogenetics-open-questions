"""Exact checks for rooted available-pair STAR. Run with assertions enabled."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations
from math import comb

import sympy as sp

from check import coalescences, restrict

TAXA = "abcdo"


def key(i, j):
    return tuple(sorted((i, j)))


def size(t):
    return 1 if isinstance(t, str) else sum(map(size, t))


def distances(t, w, above=0):
    if isinstance(t, str):
        return t, {}
    a, b = t
    x, dx = distances(a, w, above + w(size(b)))
    y, dy = distances(b, w, above + w(size(a)))
    return x + y, dx | dy | {key(i, j): -above for i in x for j in y}


def matrix(law, p, w):
    result = defaultdict(F)
    for tree, pr in law:
        for n in range(2, 6):
            factor = pr * p**(n-2) * (1-p)**(5-n)
            for mask in combinations(TAXA, n):
                for pair, d in distances(restrict(tree, mask), w)[1].items():
                    result[pair] += factor*d
    return dict(result)


def counts(n, z):
    """Pure death probabilities from n lineages with z = exp(-time)."""
    rate = lambda k: comb(k, 2)
    coeff = {rate(n): F(1)}
    yield n, z**rate(n)
    for j in range(n-1, 0, -1):
        # Integrate the inflow from state j+1 against exp(-rate(j) * time).
        coeff = {r: c*rate(j+1)/(rate(j)-r) for r, c in coeff.items()}
        coeff[rate(j)] = -sum(coeff.values())
        yield j, sum(c*z**r for r, c in coeff.items())


def histories(trees, stop):
    if len(trees) == stop:
        yield trees, F(1)
        return
    for i, j in combinations(range(len(trees)), 2):
        rest = [u for k, u in enumerate(trees) if k not in (i, j)]
        for state, q in histories(rest+[(trees[i], trees[j])], stop):
            yield state, q/comb(len(trees), 2)


def edge(trees, z):
    law = list(counts(len(trees), z))
    assert sum(q for _, q in law) == 1 and all(q >= 0 for _, q in law)
    for stop, p in law:
        for state, q in histories(trees, stop):
            yield state, p*q


def msc(z, t):
    law = defaultdict(F)
    for C, p in edge(list("cd"), z):
        for AC, q in edge(C+["a"], t):
            for ingroup, r in edge(AC+["b"], z):
                for tree, s in coalescences(ingroup+["o"]):
                    law[tree] += p*q*r*s
    assert sum(law.values()) == 1
    return list(law.items())


def outcomes(d, nj, labels=TAXA):
    if len(labels) == 3:
        return {True}
    possible = set()

    def dist(i, j):
        return d[key(i, j)] if i != j else F(0)

    rows = {i: sum(dist(i, j) for j in labels) for i in labels}
    scores = {(i, j): ((len(labels)-2)*dist(i, j)-rows[i]-rows[j] if nj else dist(i, j))
              for i, j in combinations(labels, 2)}
    for (i, j), value in scores.items():
        if value != min(scores.values()):
            continue
        group = ''.join(sorted(i+j))
        comp = ''.join(sorted(set(TAXA)-set(group)))
        if not {'cd', 'bo'}.intersection([group, comp]):
            possible.add(False)
            continue
        rest = [k for k in labels if k not in (i, j)]
        reduced = d.copy()
        for k in rest:
            reduced[key(group, k)] = (
                (dist(i, k)+dist(j, k)-dist(i, j))/2 if nj else
                (len(i)*dist(i, k)+len(j)*dist(j, k))/len(group))
        possible.update(outcomes(reduced, nj, rest+[group]))
    return possible


def test():
    p = sp.Symbol("p", positive=True)
    w = lambda k: 1
    ideal = [((tree, "o"), q) for tree, q in coalescences(["a", "b", ("c", "d")])]
    table = matrix(ideal, p, w)
    for (i, j), d in table.items():
        if j == "o":
            assert sp.expand(d) == 0
        elif (i, j) == ("a", "b"):
            assert sp.expand(d+p+(2*p-p*p)/3) == 0
        elif (i, j) != ("c", "d"):
            assert sp.expand(d+4*p/3) == 0
        else:
            assert sp.expand(d+(9*p-p*p)/3) == 0
    z = F(1, 10**6)
    law = msc(z, 1-z)
    full = matrix(law, F(1), w)
    for retention in (F(1, 4), F(1, 2), F(9, 10)):
        raw = matrix(law, retention, w)
        fixed = matrix(law, retention, lambda k: 1-((retention-1)/retention)**k)
        assert fixed == full
        for nj in (True, False):
            assert outcomes(raw, nj) == {False}
            assert outcomes(fixed, nj) == {True}
    print("Symbolic deletion law, exact finite coalescent and recovery checks passed.")


if __name__ == "__main__":
    test()
