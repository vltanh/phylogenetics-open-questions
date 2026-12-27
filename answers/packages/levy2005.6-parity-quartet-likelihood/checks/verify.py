"""Exact synthetic checks of the CFN quartet approximation's inputs and witness."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import prod
from random import Random

from quartet import (
    CHARACTERS, NAMES, PATTERNS, SPLITS, fit_star, frequencies, inner, local_scores,
    moment_difference, moments, quartet_moments, recover_pair_distances, star_projection,
)


def enumerate_edges(pendant, internal, split):
    probability = Counter()
    right = set(SPLITS[split][1])
    for noises in product((1, -1), repeat=5):
        weight = prod((1+x*y)/2 for x, y in zip((*pendant, internal), noises))
        hidden = noises[4]
        state = tuple(value*hidden if i in right else value for i, value in enumerate(noises[:4]))
        representative = tuple(value*state[0] for value in state)
        probability[representative] += weight
    return tuple(probability[p] for p in PATTERNS)


def prove_witness_arithmetic():
    a = (Q(1, 4), Q(1, 4), Q(1, 2), Q(1, 2))
    star, derivatives, residual = star_projection(a)
    n = [inner(v, v, star) for v in residual]
    den = 117675
    assert [den*x for x in n] == [1700, 3124, 3124]
    assert all(inner(u, v, star) == 0 for u in derivatives for v in residual)
    tails = []
    for sign in (1, -1):
        h = moment_difference(tuple(map(Q, (0, -1, 0, 0, 0, 1, 3*sign))))
        tails.append(h)
        c = [inner(h, v, star) for v in residual]
        assert [den*x for x in c] == ([10560, -3924, 16996] if sign == 1 else [2880, -23892, -2972])
        gains = [max(0, z)**2/value for z, value in zip(c, n)]
        winner = 2 if sign == 1 else 0
        assert all(gains[winner] > gains[j] for j in range(3) if j != winner)
        # The plug-in score converges to half the projected squared gain.
        previous_error = None
        for eps in (Q(1, 200), Q(1, 2000), Q(1, 20000)):
            perturbed = tuple(p+eps*z for p, z in zip(star, h))
            assert sum(perturbed) == 1 and min(perturbed) > 0
            fitted = fit_star(moments(perturbed))
            assert max(abs(x-float(y)) for x, y in zip(fitted, a)) < float(eps)*15
            values = local_scores(moments(perturbed))
            assert max(values, key=lambda v: v["gain_per_site"])["split"] == NAMES[winner]
            error = max(abs(v["gain_per_site"]/float(eps**2)-float(gain)/2)
                        for v, gain in zip(values, gains))
            assert previous_error is None or error < previous_error
            previous_error = error
        assert previous_error < 1e-3
    comparison = [Counter() for _ in tails]
    for subset in combinations(range(4), 3):
        for counts, h in zip(comparison, tails):
            for pattern, p, z in zip(PATTERNS, star, h):
                probability = (p+z/1000)/2
                assert probability > 0
                for sign in (-1, 1):
                    counts[subset, tuple(sign*pattern[i] for i in subset)] += probability
    assert comparison[0] == comparison[1]


def check_counts_and_inversion():
    rng = Random(27065)
    for _ in range(30):
        a = tuple(Q(rng.randint(1, 8), 9) for _ in range(4))
        internal = Q(rng.randrange(9), 9)
        for index in range(3):
            expected = enumerate_edges(a, internal, index)
            coeffs = quartet_moments(a, internal, index)
            assert frequencies(coeffs) == expected
            assert moments(expected) == coeffs
    for n in range(5, 14):
        taxa = tuple(range(n))
        dist = {frozenset(pair): Q(rng.randrange(-8, 20), 7)
                for pair in combinations(taxa, 2)}
        assert recover_pair_distances(taxa, {
            frozenset(triple): sum(dist[frozenset(pair)] for pair in combinations(triple, 2))/2
            for triple in combinations(taxa, 3)
        }) == dist


if __name__ == "__main__":
    prove_witness_arithmetic()
    check_counts_and_inversion()
    print("Exact Fisher gains, positive data, and identical full triple margins verified.")
    print("Checked 90 folded edge-law expansions, 9 exact triple inversions, and plug-in convergence.")
