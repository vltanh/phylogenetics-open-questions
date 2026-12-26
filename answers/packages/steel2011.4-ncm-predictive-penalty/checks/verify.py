"""Check boundary fits and finite risk identities on synthetic symmetric quartet laws."""

from fractions import Fraction as F
from itertools import product
from math import comb, isclose, isinf, log
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "code"))
from ncm import (affine_law, affine_optimism, bernoulli_optimism, negative_log, paired_score,
                 predictive_risk, sitewise_ml, tree_law)

PARENTS = (0, 0, 0, 3, 3)
LEAVES = (1, 2, 4, 5)


def law(states, fidelities):
    return tree_law(states, PARENTS, LEAVES, fidelities)


def boundary_examples():
    boxes = ((F(0), F(1)), (F(1, 5), F(9, 10)), (F(1, 5), F(999, 1000)))
    for states in (2, 4):
        const = (0,) * 4
        truth = law(states, (F(1, 2),) * 5)
        for box in boxes:
            candidates = [law(states, params) for params in product(box, repeat=5)]
            monotone_top = candidates[-1]
            assert sum(monotone_top.values()) == 1
            assert all(monotone_top[const] > other[const] for other in candidates[:-1])
            fits = {x: sitewise_ml(candidates, x) for x in truth}
            assert all(fits[x][x] >= truth[x] > 0 for x in truth)
            for x in truth:
                if len(set(x)) == 1:
                    assert fits[x] == monotone_top
            if box[1] == 1:
                assert isinf(predictive_risk(truth, fits))
            else:
                risk = predictive_risk(truth, fits)
                c = truth[const] * sum(py for y, py in truth.items() if len(set(y)) > 1)
                bound = float(c) * -log(5 * -log(box[1]))
                assert risk >= bound
    print("192 corner laws verify strict constant-pattern fits in binary and JC quartets")


def affine_examples():
    for states in (2, 4):
        fixed = (F(2, 3), F(1, 4), F(3, 5), F(1, 2))
        base, one = law(states, (*fixed, F(0))), law(states, (*fixed, F(1)))
        slope = {x: one[x] - base[x] for x in base}
        assert any(slope.values()) and sum(slope.values()) == 0
        a, b = F(1, 5), F(4, 5)
        m, h = F(1, 2), F(1, 10)
        lo, hi = affine_law(base, slope, a), affine_law(base, slope, b)
        fits = {x: hi if slope[x] > 0 else lo for x in base}
        c = sum(d for d in slope.values() if d > 0)
        d = sum(float(slope[x]) * (log(hi[x]) - log(lo[x])) for x in base)
        risks = []
        true_laws = []
        for theta in (m - h, m, m + h):
            truth = affine_law(base, slope, theta)
            assert truth == law(states, (*fixed, theta))
            true_laws.append(truth)
            risk = predictive_risk(truth, fits)
            train = sum(float(px) * negative_log(fits[x][x]) for x, px in truth.items())
            assert isclose(risk - train, affine_optimism(truth, lo, hi, slope), abs_tol=1e-11)
            expected_train = expected_correction = 0
            for x, px in truth.items():
                for y, py in truth.items():
                    paired_train, correction = paired_score(fits, x, y)
                    assert correction >= -1e-12
                    expected_train += float(px * py) * paired_train
                    expected_correction += float(px * py) * correction
            assert isclose(expected_train + expected_correction, risk, abs_tol=1e-11)
            assert isclose(expected_correction, risk - train, abs_tol=1e-11)
            risks.append(risk)
        assert all(true_laws[1][x] == (true_laws[0][x] + true_laws[2][x]) / 2 for x in base)
        assert isclose(risks[1] - (risks[0] + risks[2]) / 2, float(c * h**2) * d, abs_tol=1e-11)
        assert c * d > 0
    print("Two positive affine quartet families verify matched training laws, risk gaps and paired scores")


def replicate_counts():
    lo, hi = 0.05, 0.45
    for truth in (0.15, 0.25, 0.35):
        for m in (1, 2, 7, 25, 200):
            direct = 0.0
            for k in range(m + 1):
                fitted = min(hi, max(lo, k / m))
                train = -k * log(fitted) - (m - k) * log(1 - fitted)
                test = -m * truth * log(fitted) - m * (1 - truth) * log(1 - fitted)
                direct += comb(m, k) * truth**k * (1 - truth)**(m - k) * (test - train)
            exact_formula = bernoulli_optimism(truth, lo, hi, m)
            assert isclose(direct, exact_formula, abs_tol=1e-10)
        assert abs(bernoulli_optimism(truth, lo, hi, 400) - 1) < 0.02
    print("15 replicated mismatch-count penalties agree with direct log-loss expectations")


if __name__ == "__main__":
    boundary_examples()
    affine_examples()
    replicate_counts()
