#!/usr/bin/env python3
"""Exact arithmetic checks of the one-site distribution and the sharp radius."""

from fractions import Fraction as F
from itertools import product
from math import prod

SPLITS = ((2, 3), (1, 3), (1, 2))
SITES = tuple(product((0, 1), repeat=4))


def cfn_distribution(right_side, probabilities):
    mass = dict.fromkeys(SITES, F(0))
    for flip in product((0, 1), repeat=5):
        weight = prod(p if change else 1 - p for p, change in zip(probabilities, flip))
        for root_state in (0, 1):
            state = tuple(root_state ^ flip[i] ^ (flip[4] if i in right_side else 0)
                          for i in range(4))
            mass[state] += weight / 2
    assert sum(mass.values()) == 1
    return mass


def optimized_site_masses():
    # The per-site probability is affine in each edge probability. The
    # maximum over the five-dimensional cube occurs at a cube vertex.
    profiled = []
    for split in SPLITS:
        best = dict.fromkeys(SITES, F(0))
        for probabilities in product((F(0), F(1, 2)), repeat=5):
            for state, mass in cfn_distribution(split, probabilities).items():
                best[state] = max(best[state], mass)
        profiled.append(best)
    return profiled


def split_indicator(site, split):
    return site == tuple(int(i in split) for i in range(4)) or site == tuple(
        int(i not in split) for i in range(4))


def margins():
    best = optimized_site_masses()
    # A log base two ratio can be computed without floating point.
    logs = {F(1, 2) ** exponent: -exponent for exponent in range(1, 5)}
    for rival in (0, 2):
        partitioned = {x: logs[best[1][x]] - logs[best[rival][x]] for x in SITES}
        filtered = {x: int(split_indicator(x, SPLITS[1])) -
                    int(split_indicator(x, SPLITS[rival])) for x in SITES}
        summary = {}
        for x in SITES:
            largest = max(options[x] for options in best)
            optima = [i for i, options in enumerate(best) if options[x] == largest]
            summary[x] = F(int(1 in optima) - int(rival in optima), len(optima))
        assert partitioned == filtered == summary
        yield partitioned


def verify():
    by_rival = tuple(margins())
    checked = 0
    for numerator in range(1, 64):
        rho = F(numerator, 128)
        u, v = 1 - 2*rho, 1 - 2*rho**3
        baseline = cfn_distribution(SPLITS[0], (rho, rho**3, rho, rho**3, rho**3))
        gaps = [sum(baseline[x] * margin[x] for x in SITES) for margin in by_rival]
        d = v*rho**2 * (1 - rho + rho**4)
        assert gaps == [d, v*(u-v)**2/4]
        assert gaps[0] - gaps[1] == -u*v*rho**3
        assert 0 < d < gaps[1]

        threshold = d / (1 + d)
        for margin, gap in zip(by_rival, gaps):
            assert min(margin.values()) == -1
            for eta in (threshold/2, threshold, (1+threshold)/2):
                point_masses = [sum(((1-eta)*baseline[x] + eta*(x == adverse)) * margin[x]
                                    for x in SITES) for adverse in SITES]
                assert min(point_masses) == (1-eta)*gap - eta
                checked += len(point_masses)
        for eta, sign in ((threshold/2, 1), (threshold, 0), ((1+threshold)/2, -1)):
            worst = (1-eta)*d - eta
            assert ((worst > 0) - (worst < 0)) == sign

    print(f"63 exact CFN parameters and {checked} point-mass contamination comparisons")


if __name__ == "__main__":
    verify()
