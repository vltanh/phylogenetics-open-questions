"""Check the increment moments and selected-cherry calculation with rationals."""
from fractions import Fraction as F
from itertools import product
import json
from math import prod
from pathlib import Path


def bernoulli_mass(rates, bits):
    return prod(p if bit else 1 - p for p, bit in zip(rates, bits, strict=True))


def factor(p, q):
    return 1 + (p - q)**2 / (q * (1 - q))


def increments(r, change):
    return (1 - change,) + (change / (r - 1),) * (r - 1)


def check_moments():
    p = (F(1, 9), F(1, 7))
    q = (F(1, 10), F(1, 8))
    k = 3
    outcomes = tuple(product((False, True), repeat=len(p) * k))
    p_mass = tuple(bernoulli_mass(p * k, x) for x in outcomes)
    q_mass = tuple(bernoulli_mass(q * k, x) for x in outcomes)
    assert sum(p_mass) == sum(q_mass) == 1
    moment = sum(u**2 / v for u, v in zip(p_mass, q_mass, strict=True))
    assert moment == prod(factor(u, v) for u, v in zip(p, q, strict=True))**k

    for r in (2, 4):
        for u, v in zip(p, q, strict=True):
            p_increments = increments(r, u)
            q_increments = increments(r, v)
            assert sum(p_increments) == sum(q_increments) == 1
            assert sum(x**2 / y for x, y in zip(p_increments, q_increments, strict=True)) == factor(u, v)

    # A randomized rule with a statistic selected on the same sites.
    def fail(bits):
        largest = max(sum(bits[edge::len(p)]) for edge in range(len(p)))
        return (F(0), F(1, 4), F(1, 2), F(1))[largest]

    risk_p = sum(prob * fail(x) for prob, x in zip(p_mass, outcomes, strict=True))
    risk_q = sum(prob * fail(x) for prob, x in zip(q_mass, outcomes, strict=True))
    assert risk_p**2 <= risk_q * moment
    return {"sites": k, "edge_states": len(outcomes), "moment": str(moment),
            "adaptive_risk": str(risk_p), "comparator_risk": str(risk_q)}


def check_cherries():
    theta = F(3, 4)
    m, k = 3, 4
    pendant_flip = (1 - theta) / 2
    signs = tuple(product((False, True), repeat=2))
    positive = sum(bernoulli_mass((pendant_flip,) * 2, pair) for pair in signs if pair[0] == pair[1])
    assert positive == (1 + theta**2) / 2
    rho = positive**k
    selected = F(0)
    for bits in product((False, True), repeat=m * k):
        if any(all(bits[j::m]) for j in range(m)):
            selected += bernoulli_mass((positive,) * (m * k), bits)
    assert selected == 1 - (1 - rho)**m > rho
    return {"cherries": m, "sites": k, "pendant_fidelity": str(theta),
            "fixed_perfect": str(rho), "selected_perfect": str(selected)}


if __name__ == "__main__":
    result = json.dumps({"change_of_measure": check_moments(), "adaptive_cherries": check_cherries()}, indent=2) + "\n"
    path = Path(__file__).with_name("results.json")
    if path.exists():
        assert path.read_text() == result
    else:
        path.write_text(result)
    print("Verified the exact increment moment and selected-cherry inflation.")
