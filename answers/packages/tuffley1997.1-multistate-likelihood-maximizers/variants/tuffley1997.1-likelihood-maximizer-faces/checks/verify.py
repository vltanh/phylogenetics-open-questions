#!/usr/bin/env python3
"""Independent exact-rational checks; these are not substitutes for Lean proofs."""
from fractions import Fraction as F
from itertools import product
from random import Random
from certify import certificate, components, likelihood


def markov_likelihood(edges, states, q, r):
    vertices = sorted(set(states) | {v for e in edges for v in e})
    root = vertices[0]
    unobserved = [v for v in vertices if v not in states]
    result = F(0)
    for latent in product(range(r), repeat=len(unobserved)):
        label = {**states, **dict(zip(unobserved, latent))}
        w = F(1, r)
        for (u, v), p in zip(edges, q):
            w *= (1 - p if label[u] == label[v] else 0) + p / r
        result += w
    return result


def exhaustive_minimum(edges, states):
    valid = [k for mask in range(1 << len(edges))
             for ok, k in [components(edges, states,
                            {i for i in range(len(edges)) if mask >> i & 1})] if ok]
    return min(valid)


def main():
    rng = Random(20261129)
    tests = 0
    examples = [
        ([('o','a'),('o','b'),('o','c')], ['a','b','c']),
        ([('o','u'),('o','a'),('o','b'),('u','c'),('u','d')], ['a','b','c','d']),
        ([('a','u'),('u','v'),('v','b')], ['a','b']),
    ]
    for edges, leaves in examples:
        for r in (2, 3, 4):
            for _ in range(45):
                states = {v: rng.randrange(r) for v in leaves}
                q = [rng.choice((F(0),F(1,4),F(1,2),F(3,4),F(1))) for _ in edges]
                cert = certificate(edges, states, q, r)
                minimum = exhaustive_minimum(edges, states)
                assert cert['minimum_observed_components'] == minimum
                observed = likelihood(edges, states, q, r)
                assert observed == markov_likelihood(edges, states, q, r)
                assert cert['maximizer'] == (observed == F(1, r ** minimum))
                tests += 1
    # All three-state labelings and all ternary boundary patterns on a star.
    edges = [('o','a'),('o','b'),('o','c')]
    for colors in product(range(3), repeat=3):
        states = dict(zip(['a','b','c'], colors))
        for q in product((F(0),F(1,2),F(1)), repeat=3):
            cert = certificate(edges, states, q, 3)
            observed = likelihood(edges, states, q, 3)
            assert cert['maximizer'] == (str(observed) == cert['maximum_likelihood'])
            tests += 1
    # Tuffley-Steel's continuum: two certain cuts, one arbitrary cut.
    for t in (F(0),F(1,7),F(1,2),F(1)):
        q = [F(1),F(1),t]
        states = {'a':0,'b':1,'c':2}
        assert likelihood(edges, states, q, 3) == F(1,27)
        assert certificate(edges, states, q, 3)['maximizer']
        tests += 1
    print(f'PASS: {tests} exact checks, including 729 exhaustive three-state star cases; '
          '405 Markov/random-cluster and parsimony/component comparisons; continuum endpoints.')


if __name__ == '__main__':
    main()
