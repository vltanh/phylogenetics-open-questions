"""Synthetic enumeration and independent arithmetic for the hard-polytomy test."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import exp, isfinite, log, log2, sqrt, ceil
from pathlib import Path
import json
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "code"))
from hard_polytomy import FoldTest, confidence_radius, resolve_trifurcation


@lru_cache(maxsize=None)
def rooted_binary_hierarchies(taxa):
    """Enumerate rooted binary trees by unordered root splits."""
    if len(taxa) == 1:
        return (frozenset(),)
    first, *rest = sorted(taxa)
    result = []
    for size in range(len(rest)):
        for subset in combinations(rest, size):
            left = frozenset((first, *subset))
            right = taxa - left
            root_children = frozenset(side for side in (left, right) if len(side) >= 2)
            for l in rooted_binary_hierarchies(left):
                for r in rooted_binary_hierarchies(right):
                    result.append(l | r | root_children)
    return tuple(result)


def check_contractions(stats):
    for n in range(3, 8):
        taxa = frozenset(range(1, n+1))
        trees = rooted_binary_hierarchies(taxa)
        incidence = defaultdict(set)
        for tau in trees:
            assert len(tau) == n-2
            for clade in tau:
                incidence[tau - {clade}].add(clade)
                stats["binary_deletion_witnesses"] += 1
        assert len(incidence)*3 == len(trees)*(n-2)
        for face, added in incidence.items():
            assert set(resolve_trifurcation(face, taxa)) == added
            stats["codimension_one_faces"] += 1


def check_test_inversion(stats):
    leaves = frozenset((1, 2, 3, 4))
    spine = frozenset((1, 2))
    face = frozenset((spine,))
    resolves = resolve_trifurcation(face, leaves)
    alternative = FoldTest(leaves, 2.0)
    null = FoldTest(leaves, 2.0, fixed_face=face)
    mean_alt = {spine: 1.0}
    mean_null = {spine: 1.0, resolves[0]: 0.6}
    for i in range(1, 13_201):
        alternative.add({spine:1.0, resolves[(i-1)%3]:1.0})
        null.add({spine:1.0, resolves[0 if i%10 < 8 else i%2+1]:1.0})
        if i < 10 or i%200 == 0:
            level = alternative.evaluate(face, mean_alt)
            thresholded = alternative.select(mean_alt, 0.0, 0.05)
            if level < 0.05:
                assert thresholded == face
            assert null.evaluate(face, mean_null) == 1.0
            for alpha in (0.01, 0.05, 0.125, 0.3):
                radius = confidence_radius(i, 2.0, 0.5*alpha/(i*(i+1)))
                s = alternative.folds(resolves)
                minimum_mixture = min(
                    sum(exp(-2.0**(-k)*item/2.0-i*2.0**(-2*k)/2)
                        /((k+1)*(k+2)) for k in range(1 + i.bit_length()))
                    for item in s
                )
                passed = radius < 1.0 and minimum_mixture >= 4/alpha
                assert (level < alpha) == passed
                stats["independent_level_inversions"] += 1
    assert alternative.running_log_level < log(.05)
    assert alternative.select(mean_alt, 0.0, .05) == face
    assert alternative.evaluate(face, mean_alt, error=.9) == 1.0
    for gamma in (F(1,64), F(1,8), F(1,2), F(1)):
        k = ceil(log2(2/gamma))
        frac = F(1,2**k)
        assert gamma/4 <= frac <= gamma/2
        assert frac*gamma/2-frac**2/2 >= gamma**2/16
        stats["exact_tilt_witnesses"] += 1


def check_finite_null_crossings(stats):
    for p in (F(1,2), F(3,5), F(3,4)):
        test = FoldTest((1,2,3), 1.0)
        survived = {0: F(1)}
        mass_crossed = F(0)
        for n in range(1, 61):
            test.n = n
            alive = defaultdict(F)
            for total, weight in survived.items():
                for successor, probability in ((total+1,p), (total-1,1-p)):
                    if test.log_mixture(successor) >= log(5):
                        mass_crossed += probability * weight
                    else:
                        alive[successor] += probability * weight
                    stats["exact_null_path_transitions"] += 1
            survived = alive
            assert mass_crossed + sum(alive.values()) == 1
            assert mass_crossed <= F(1,5)
        assert mass_crossed > 0


def check_numeric_scale(stats):
    leaves = frozenset((1, 2, 3))
    topology = frozenset((1, 2))
    for radius in (1e308, 5e-324):
        test = FoldTest(leaves, radius)
        test.add({topology: radius})
        test.add({topology: radius})
        assert test.evaluate(frozenset(), {topology: radius}) == 1
        assert isfinite(test.log_mixture(2 * F(radius)))
        stats["extreme_radius_null_checks"] += 1
    assert isfinite(confidence_radius(10_000, 1e308, 0.05))
    small = FoldTest((1, 2, 3, 4), 5e-324)
    face = frozenset((topology,))
    small.add({topology: 5e-324})
    assert small.evaluate(face, {topology: 5e-324}, error=1e308) == 1
    test = FoldTest((1, 2, 3, 4), 1.0)
    try:
        test.add({frozenset((1, 2)): 1.0, frozenset((1, 2, 3)): 2.0**-54})
    except ValueError:
        pass
    else:
        raise AssertionError("a sample beyond the support radius was accepted")


def check_obstructions(stats):
    for raw in (7, 13, 19, 29):
        eps, delta, mean = F(1,raw), F(1,13), -F(1,3)
        added_length = (-(1-eps)*mean+delta)/eps
        assert (1-eps)*mean+eps*added_length == delta
        assert (1-eps)*mean-eps*added_length < 0
        assert 2*delta < 1
        for n in (1, 5, 19):
            assert 0 < 1-(1-eps)**n <= n*eps
            stats["exact_contamination_bounds"] += 1
    for u in (F(1,1000), F(1,32), F(1,12), F(1,6)):
        q, p = F(1,2)-u, F(1,2)+u
        assert max(2*q-1, (1-q)-1) == -2*u
        kl = q*log(q/p)+(1-q)*log((1-q)/(1-p))
        assert abs(kl - 2*u*log((1+2*u)/(1-2*u))) < 1e-12
        assert 0 < kl <= 16*u**2
        stats["drift_lower_bound_checks"] += 1


if __name__ == "__main__":
    stats = Counter()
    check_contractions(stats)
    check_test_inversion(stats)
    check_finite_null_crossings(stats)
    check_numeric_scale(stats)
    check_obstructions(stats)
    print(json.dumps(dict(stats), indent=2, sort_keys=True))
