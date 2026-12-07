#!/usr/bin/env python3
"""Check rational star PGFs and numerical nonstar integration."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from math import exp, isclose, prod
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'src'))
from quartet_gap import (gaps, histories, integrate_monomial, locus_pgf, moments,
                         one_site_coefficients, power, signal_to_noise, success_probability)


def approximately(x, y, tolerance=1e-10):
    assert isclose(x, y, abs_tol=tolerance, rel_tol=tolerance), (x, y)


def check_fixed_genealogy(history):
    """Compare the grouped polynomial to direct rational JC enumeration."""
    edge_masks = sorted(child for merge in history for child in merge)
    attenuation = {child: F(j,9) for j,child in enumerate(edge_masks,1)}
    parents = {child: a | b for a,b in history for child in (a,b)}
    node_masks = tuple(sorted(set(edge_masks) | {15}))
    expected = defaultdict(F)
    for values in product(range(4), repeat=len(node_masks)):
        node = dict(zip(node_masks,values,strict=True))
        score_ab = (node[1]!=node[2]) + (node[4]!=node[8])
        score_ac = (node[1]!=node[4]) + (node[2]!=node[8])
        score_ad = (node[1]!=node[8]) + (node[2]!=node[4])
        p = F(1,4)
        for child,parent in parents.items():
            x = attenuation[child]
            p *= (1-x)/4 + (x if node[child]==node[parent] else 0)
        expected[score_ac-score_ab,score_ad-score_ab] += p

    actual = defaultdict(F)
    for term,coefficient in one_site_coefficients(history).items():
        actual[term[:2]] += F(coefficient,4**7) * prod(
            attenuation[child]**exponent
            for child,exponent in zip(edge_masks,term[2:],strict=True))
    assert actual == expected
    assert sum(actual.values()) == 1


check_fixed_genealogy(((1,2),(4,8),(3,12)))
check_fixed_genealogy(((1,2),(3,4),(7,8)))
for history in histories():
    assert integrate_monomial(history,(0,)*6,F(1,2),()) == F(1,18)
try:
    power({(0,0):F(1)},-1,2)
except ValueError as error:
    assert 'nonnegative' in str(error)
else:
    raise AssertionError('negative powers must be rejected')
assert success_probability({(0,0):F(1)},0,random_ties=True) == F(1,3)

assert len(histories()) == 18
assert {gaps(p) for p in product(range(4), repeat=4)} == {
    (-2, 0), (-1, 0), (0, -2), (0, -1), (0, 0), (1, 1), (2, 2)
}
star_one = locus_pgf(1, F(1, 2))
star_two = locus_pgf(2, F(1, 2))
for sites, pgf in [(1, star_one), (2, star_two)]:
    assert sum(pgf.values()) == 1
    assert all(p >= 0 for p in pgf.values())
    mean, (a, b, cov) = moments(pgf, sites)
    assert mean == (0, 0)
    assert a == b == 2 * cov > 0
    for loci in (1, 2, 4):
        assert success_probability(pgf, loci, random_ties=True) == F(1, 3)
        assert 0 < success_probability(pgf, loci) < F(1, 3)
assert star_two != power(star_one, 2, 2)
var_one = moments(star_one)[1][0]
var_two = moments(star_two, 2)[1][0]
assert var_one / 2 < var_two < var_one
for sites in (1, 2, 3, 200):
    assert signal_to_noise(10, sites, F(1, 2)) == (0, F(1, 2))

cases = [
    # Balanced root at 2, cherries at .7 and 1.1.
    (((.7, (1, 2, 4, 8)), (.4, (3, 4, 8)), (.9, (3, 12))),
     (1.4, 2.2, 4., 4.), 2.2),
    # Comb root at 2, AB at .7 and ABC at 1.1.
    (((.7, (1, 2, 4, 8)), (.4, (3, 4, 8)), (.9, (7, 8))),
     (1.4, 4., 2.2, 4.), .4),
]
for epochs, (same_a, same_b, rival_a, rival_b), length in cases:
    mu = .25
    pgf = locus_pgf(1, mu, epochs)
    approximately(sum(pgf.values()), 1)
    assert min(pgf.values()) >= -1e-11
    mean, (a, b, co) = moments(pgf)
    separation = .75 * (exp(-mu * same_a) + exp(-mu * same_b)
                         - exp(-mu * rival_a) - exp(-mu * rival_b)) / (1 + 2 * mu)
    approximately(mean[0], separation)
    approximately(mean[1], separation)
    approximately(a, b)
    assert a > abs(co)
    for u, v in pgf:
        approximately(pgf[u, v], pgf[v, u])
    assert 1/3 < success_probability(pgf, 2, random_ties=True) < 1

    mu = 1e-5
    mean, (a, b, co) = moments(locus_pgf(1, mu, epochs))
    shared = exp(-length) / 3
    approximately(mean[0] / mu, 1.5 * length, .0002)
    approximately(a / mu, 3 * (length + 2 * shared), .0002)
    approximately(co / mu, 3 * (length + shared), .0002)

    mean, (a, b, co) = moments(locus_pgf(1, 30., epochs))
    approximately(mean[0], 0)
    approximately(a, .75)
    approximately(co, .375)
    ratio, correlation = signal_to_noise(3,1,30,iter(epochs))
    rate = 30
    minimum = min(same_a,same_b,rival_a,rival_b)
    eta = (same_a == minimum) + (same_b == minimum)
    eta -= (rival_a == minimum) + (rival_b == minimum)
    leading = (F(3,4)**.5 * eta * 3**.5 * exp(-rate*minimum)) / (1+2*rate)
    assert abs(ratio/leading-1) < .01
    approximately(correlation,.5,.001)

print('PASS: 18 histories, seven gap outcomes, rational linked-site star law,')
print('      finite balanced/comb MSC, exact signal normalization, and rate limits.')
print('      Direct rational symbol enumeration, history masses and high-rate SNR passed.')
