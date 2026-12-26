"""Independent reset-forest likelihood and high-precision loss checks."""

from collections import defaultdict
from decimal import Decimal, localcontext
from fractions import Fraction as F
from itertools import product
from json import dumps
from math import isfinite, isinf, prod
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "code"))
from ncm import bernoulli_optimism, negative_log, predictive_risk, sitewise_ml, tree_law


def reset_forest_law(states, parents, leaves, fidelity):
    law = defaultdict(F)
    for copied in product((False, True), repeat=len(parents)):
        roots = [0]
        for child, (parent, keep) in enumerate(zip(parents, copied, strict=True), 1):
            roots.append(roots[parent] if keep else child)
        components = tuple(sorted({roots[i] for i in leaves}))
        cut_mass = prod(x if keep else 1 - x for x, keep in zip(fidelity, copied, strict=True))
        for values in product(range(states), repeat=len(components)):
            labels = dict(zip(components, values, strict=True))
            law[tuple(labels[roots[i]] for i in leaves)] += cut_mass / states ** len(components)
    return law


def exact_affine_checks():
    parents = (0, 0, 0, 3, 3)
    leaves = (1, 2, 4, 5)
    cases = 0
    for states in (2, 3):
        for params in product((F(0), F(1), F(8, 11)), repeat=len(parents)):
            law = reset_forest_law(states, parents, leaves, params)
            assert sum(law.values()) == 1
            assert law == tree_law(states, parents, leaves, params)
            cases += 1
    return cases


def decimal_value(p):
    return Decimal(p.numerator) / Decimal(p.denominator)


def decimal_risk(truth, fit):
    with localcontext() as ctx:
        ctx.prec = 65
        return sum(decimal_value(px * py) * -decimal_value(fit[x][y]).ln()
                   for x, px in truth.items() for y, py in truth.items())


def indistinguishable_priors():
    def law(theta):
        return reset_forest_law(3, (0, 0), (1, 2), (F(2, 5), theta))

    low, high = law(F(1, 10)), law(F(9, 10))
    laws = {p: law(p) for p in (F(1, 4), F(1, 2), F(3, 4))}
    fit = {obs: sitewise_ml((low, high), obs) for obs in low}
    left, mid, right = laws.values()
    for x, y in product(mid, repeat=2):
        assert mid[x] * mid[y] == sum(a[x] * b[y] for a, b in product((left, right), repeat=2)) / 4
    gap = decimal_risk(mid, fit) - (decimal_risk(left, fit) + decimal_risk(right, fit)) / 2
    assert gap > Decimal("0.000001")
    return str(gap)


def tiny_support():
    tiny = F(1, 2**2200)
    assert isfinite(negative_log(tiny))
    assert isinf(predictive_risk({0: 1 - tiny, 1: tiny}, {0: {0: F(1), 1: F(0)}, 1: {0: F(0), 1: F(1)}}))


if __name__ == "__main__":
    tiny_support()
    assert abs(bernoulli_optimism(0.25, 0.05, 0.45, 4000) - 1) < 0.005
    print(dumps({
        "independent_reset_forest_laws": exact_affine_checks(),
        "same_training_product_risk_gap": indistinguishable_priors(),
        "tiny_positive_support_and_infinite_risk": True,
        "large_replicate_binomial_weights": True,
    }, indent=2))
