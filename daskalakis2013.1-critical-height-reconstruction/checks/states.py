#!/usr/bin/env python3
"""Exact checks for the new literal Markov/product and infinite-support laws.

These checks enumerate finite laws and evaluate exact geometric series. They do
not compile Lean or construct the sequence-valued CTMC.
"""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product
import sympy as sp


def equal_input(pi, q):
    return {a: {b: q * (a == b) + (1-q) * pi[b] for b in pi} for a in pi}


def circulant(weights):
    n = len(weights)
    return {a: {b: weights[(b-a) % n] for b in range(n)} for a in range(n)}


def configurations():
    p = {-1: F(1, 2), 1: F(1, 2)}
    yield p, {x: F(x) for x in p}, equal_input(p, F(1, 2)), equal_input(p, F(3, 4)), F(1, 2), F(3, 4)
    p = {i: F(1, 4) for i in range(4)}
    # Nonreversible stationary kernels: clockwise and counterclockwise masses differ.
    yield p, {i: F((-1)**i) for i in p}, circulant([F(5, 8), F(1, 4), F(1, 8), F(0)]), circulant([F(3, 4), F(0), F(0), F(1, 4)]), F(1, 2), F(1, 2)
    p = {-3: F(1, 36), -1: F(1, 4), 0: F(4, 9), 1: F(1, 4), 3: F(1, 36)}
    yield p, {x: F(x) for x in p}, equal_input(p, F(1, 3)), equal_input(p, F(2, 3)), F(1, 3), F(2, 3)


def add_laws(p, q):
    out = defaultdict(F)
    for (x, y), a in p.items():
        for (u, v), b in q.items():
            out[x+u, y+v] += a*b
    return dict(out)


def marking_checks():
    sites, blocks, retained = 0, 0, 0
    for pi, w, ka, kb, qa, qb in configurations():
        assert sum(pi.values()) == 1
        for kernel, eigenvalue in [(ka, qa), (kb, qb)]:
            assert all(sum(kernel[a].values()) == 1 for a in pi)
            assert all(sum(pi[a]*kernel[a][b] for a in pi) == pi[b] for b in pi)
            assert all(sum(kernel[a][b]*w[b] for b in pi) == eigenvalue*w[a] for a in pi)
        assert sum(pi[a]*w[a] for a in pi) == 0
        assert sum(pi[a]*w[a]**2 for a in pi) == 1
        kappa = sum(pi[a]*w[a]**4 for a in pi)
        C = max(F(3), kappa)
        site = {}
        for paired in [False, True]:
            triples = {(a, x, y): pi[a]*ka[a][x]*(kb[a][y] if paired else pi[y])
                       for a, x, y in product(pi, repeat=3)}
            assert sum(triples.values()) == 1
            observed = defaultdict(F)
            for (a, x, y), probability in triples.items():
                observed[w[x], w[y]] += probability
            site[paired] = dict(observed)
            assert sum(x*y*p for (x, y), p in observed.items()) == (qa*qb if paired else 0)
            for coordinate in [0, 1]:
                assert sum(z[coordinate]*p for z, p in observed.items()) == 0
                assert sum(z[coordinate]**2*p for z, p in observed.items()) == 1
                assert sum(z[coordinate]**4*p for z, p in observed.items()) == kappa
            sites += 1
        block = {}
        for length in range(1, 4):
            for mask in product([False, True], repeat=length):
                law = {(F(0), F(0)): F(1)}
                for paired in mask:
                    law = add_laws(law, site[paired])
                mean = qa*qb*sum(mask)
                assert sum(law.values()) == 1
                assert sum(x*y*p for (x, y), p in law.items()) == mean
                for coordinate in [0, 1]:
                    assert sum(z[coordinate]*p for z, p in law.items()) == 0
                    assert sum(z[coordinate]**2*p for z, p in law.items()) == length
                    assert sum(z[coordinate]**4*p for z, p in law.items()) == length*kappa+3*length*(length-1)
                assert sum((x*y-mean)**2*p for (x, y), p in law.items()) <= C*length**2
                block[mask] = law
                blocks += 1
        for masks in [((True, True), (False, False)), ((True, False), (False, True)), ((True, True), (True, True))]:
            means = [qa*qb*sum(m) for m in masks]
            average_mean = sum(means)/4
            expectation = F(0)
            variance = F(0)
            cross = F(0)
            for (x, y), p in block[masks[0]].items():
                for (u, v), q in block[masks[1]].items():
                    value = (x*y+u*v)/4
                    expectation += p*q*value
                    variance += p*q*(value-average_mean)**2
                    cross += p*q*(x*y-means[0])*(u*v-means[1])
            assert expectation == average_mean
            assert cross == 0
            assert variance <= C/2
            retained += 1
    return {'literal_site_laws': sites, 'literal_block_laws': blocks, 'retained_tensor_laws': retained}


def infinite_support_checks():
    # These are full geometric laws, not finite-prefix approximations.
    z, r = sp.symbols('z r', positive=True)
    pgf = (1-r)/(1-r*z)
    mean = sp.diff(pgf, z).subs(z, 1)
    second = sp.diff(pgf, z, 2).subs(z, 1) + mean
    assert sp.simplify(pgf.subs(z, 1)-1) == 0
    assert sp.simplify(second-r*(1+r)/(1-r)**2) == 0
    cases = 0
    for ratio, threshold, b in product([F(1, 4), F(1, 2), F(3, 4)], range(1, 9), [F(0), F(1, 7), F(1, 2), F(1)]):
        tail = ratio**threshold
        second = ratio*(1+ratio)/(1-ratio)**2
        assert tail <= second/threshold**2
        # Conditional event mass b before threshold and 1 after it.
        mixture = (1-tail)*b+tail
        assert mixture <= tail+b
        assert 0 <= mixture <= 1
        cases += 1
    return cases


if __name__ == '__main__':
    result = marking_checks()
    result['infinite_support_geometric_checks'] = infinite_support_checks()
    print(result)
    print('Exact actual-law diagnostics passed; Lean and CTMC construction were not run.')
