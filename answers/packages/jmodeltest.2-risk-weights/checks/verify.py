"""Exact rational and floating-point checks for synthetic fitted branch vectors."""

from fractions import Fraction as Q
from itertools import combinations, product
from math import isclose, log
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from risk_weights import (action_weights, conditional_summary_bounds, recover_class_masses,
                          risks, summary_bounds)


def collinear_distances(coords):
    return tuple(tuple(abs(a - b) for b in coords) for a in coords)


def check_exact():
    first = collinear_distances((1, 3, 5))
    second = collinear_distances((1, Q(5, 2), 5))
    p = (Q(1, 4), Q(1, 2), Q(1, 4))
    q = (Q(1, 6), Q(8, 15), Q(3, 10))
    assert p != q and risks(first, p) == risks(second, q) == (2, 1, 2)
    center_rare = (Q(49, 100), Q(1, 50), Q(49, 100))
    assert risks(collinear_distances((1, 2, 3)), center_rare) == (1, Q(49, 50), 1)
    assert recover_class_masses(first, (2, 1, 2)) == (((0,), (1,), (2,)), p)
    assert recover_class_masses(second, (2, 1, 2)) == (((0,), (1,), (2,)), q)
    assert recover_class_masses(((0,),), (5,)) == (((0,),), (1,))
    tri = ((0, 3, 4), (3, 0, 5), (4, 5, 0))
    assert recover_class_masses(tri, risks(tri, q))[1] == q
    check_count = 0
    for coords in combinations((1, 2, 3, 5, 7, 11, 15), 4):
        distances = collinear_distances(coords)
        for numerator in product((0, 1, 4), repeat=4):
            if not sum(numerator):
                continue
            mass = tuple(Q(x, sum(numerator)) for x in numerator)
            scores = tuple(r + Q(5, 9) for r in risks(distances, mass))
            assert recover_class_masses(distances, scores)[1] == mass
            check_count += 1
    dup = collinear_distances((1, 3, 1, 6))
    dclass, mass = recover_class_masses(dup, risks(dup, (Q(1, 6), Q(1, 3), Q(1, 6), Q(1, 3))))
    assert dclass == ((0, 2), (1,), (3,)) and mass == (Q(1, 3),) * 3
    assert summary_bounds(dclass, mass, (0, 1, 6, 2)) == (1, 3)
    rng = Random(41)
    for _ in range(250):
        feature = [rng.choice([None] + list(range(-2, 3))) for _ in range(9)]
        classes = ((0, 1), (2, 3, 4), (5, 6), (7, 8))
        masses = (Q(1, 10), Q(2, 10), Q(3, 10), Q(4, 10))
        values = []
        for point in product(*classes):
            terms = [(feature[i], p) for i, p in zip(point, masses) if feature[i] is not None]
            if terms:
                values.append(sum(value * p for value, p in terms) / sum(p for _, p in terms))
        assert conditional_summary_bounds(classes, masses, feature) == (min(values), max(values))
    for denominator in (10, 1000, 100000):
        distance = collinear_distances((1, 1 + Q(1, denominator), 3))
        p = (Q(1, 3), Q(1, 3), Q(1, 3))
        q = (Q(1, 2), Q(1, 6), Q(1, 3))
        change = tuple(b - a for a, b in zip(risks(distance, p), risks(distance, q)))
        assert max(map(abs, change)) == Q(1, 6 * denominator)
        assert recover_class_masses(distance, risks(distance, q))[1] == q
    return check_count


def check_action_weights():
    rng = Random(22)
    count = 0
    for width in range(2, 9):
        for _ in range(12):
            scores = [rng.randrange(21) for _ in range(width)]
            reference = [rng.randrange(1, 20) for _ in scores]
            prior = [p / sum(reference) for p in reference]
            gaps = [r - min(scores) for r in scores]
            for rho in (0, 0.01, 0.23, 0.6, 1):
                q = action_weights(scores, reference, rho)
                assert isclose(sum(q), 1.0, abs_tol=1e-14) and min(q) >= 0
                assert isclose(sum(p*g for p, g in zip(q, gaps)),
                               rho * sum(p*g for p, g in zip(prior, gaps)), abs_tol=1e-13)
                transformed = action_weights([3*r - 10 for r in scores], reference, rho)
                assert all(isclose(a, b, abs_tol=3e-14) for a, b in zip(q, transformed))
                refined = action_weights(scores + [scores[0]],
                                         [reference[0] / 4] + reference[1:] + [reference[0] * 3 / 4],
                                         rho)
                merged = (refined[0] + refined[-1], *refined[1:-1])
                assert all(isclose(a, b, abs_tol=3e-14) for a, b in zip(q, merged))
                if 0 < rho < 1 and max(gaps):
                    a, b = gaps.index(0), gaps.index(max(gaps))
                    beta = ((log(q[a] / prior[a]) - log(q[b] / prior[b])) / max(gaps))
                    pbest = [p if gap == 0 else 0.0 for p, gap in zip(prior, gaps)]
                    pbest = [p / sum(pbest) for p in pbest]
                    for mix in (0, 0.2, 0.7):
                        candidate = [mix * p + (1 - mix) * m for p, m in zip(q, pbest)]
                        kl = lambda p, m: sum(a * log(a / b) for a, b in zip(p, m) if a)
                        delta = sum((x-y)*g for x, y, g in zip(q, candidate, gaps))
                        assert isclose(kl(candidate, prior) - kl(q, prior),
                                       kl(candidate, q) + beta * delta, abs_tol=2e-13)
                count += 1
    assert action_weights([4, 4], [1, 3], 0) == (0.25, 0.75)
    assert action_weights([0, 1, 0], [3, 2, 1], 0) == (0.75, 0, 0.25)
    concentrated = action_weights([0, 1], [1e-300, 1e300], 0.3)
    assert isclose(concentrated[1], 0.3, abs_tol=1e-12)
    return count


if __name__ == "__main__":
    print(f"{check_exact()} exact inverses and 250 conditional ranges, plus duplicate examples")
    print(f"{check_action_weights()} regret, affine invariance, duplicate, and KL checks")
