"""Rational checks of weighted absorption, continuous split ages and concordance."""

from fractions import Fraction as F
from itertools import product

from verify import PAIRS, probability_table, resolvent


def pair_transform(rho, nu):
    """Condition on how many carriers hold material at both loci."""
    g = 1 / (1 + 4 * nu)
    d0 = 6 + 8 * nu
    d1 = 3 + rho + 8 * nu
    d2 = 1 + 2 * rho + 8 * nu
    value1 = (2 * g + 1 / d2 + rho * 2 * g / d0) / (d1 - 2 * rho / d2 - 4 * rho / d0)
    return (1 + 2 * rho * value1) / d2


def check_pair():
    initial = (((0, 1, 1), (0, 2, 2)), (0, 0))
    for rho, nu in product((F(0), F(1, 8), F(7, 10), F(10)), (F(0), F(2, 5), F(3))):
        joint = resolvent({initial: F(1)}, rho, (3, 3), nu)
        total = sum(joint.values())
        assert isinstance(total, F) and total == pair_transform(rho, nu)
        assert total >= 1 / (1 + 4 * nu)**2
        if rho == 0:
            assert total == 1 / (1 + 8 * nu)


def triple(ages, rho=F(7, 10), nu=F(2, 5)):
    observed = (4, 4)
    weights = {}
    same = {}
    for sister in PAIRS:
        table, coeff = probability_table(sister, rho, nu, ages)
        assert sum(table.values()) == 1
        assert all(isinstance(p, F) and p >= 0 for p in table.values())
        assert sum(coeff[0, 0].values()) == 1
        for pair in PAIRS:
            branch = ages[1] / (ages[1] + 1)
            expected = branch / 3 + (1 - branch if sister == pair else 0)
            for locus in (0, 1):
                prior = sum(p for h, p in coeff[0, 0].items() if h[locus] == pair)
                assert prior == expected
                g = 1 / (1 + 4 * nu)
                for rate in ages[:1 if pair == sister else 2]:
                    g *= rate / (rate + 4 * nu)
                mask = (pair, 0) if locus == 0 else (0, pair)
                assert sum(coeff[mask].values()) == g
        same[sister] = sum(p for (a, b), p in coeff[0, 0].items() if a == b)
        for (y, h), p in table.items():
            if y == observed:
                weights[sister, h] = p / 3
    evidence = sum(weights.values())
    assert evidence > 0
    posterior = {key: w / evidence for key, w in weights.items()}
    assert sum(posterior.values()) == 1
    assert len(set(same.values())) == 1 and 0 < same[3] < 1
    return posterior, evidence, same[3]


def main():
    check_pair()
    ages = (F(4), F(20, 13))
    posterior, evidence, same = triple(ages)
    species = {s: sum(p for (t, _), p in posterior.items() if t == s) for s in PAIRS}
    assert species[3] > species[5] == species[6]
    mode = max(posterior, key=posterior.get)
    assert mode == (3, (3, 3))
    agreement = sum(w for (_, (a, b)), w in posterior.items() if a == b)
    share = sum(w * h.count(3) / 2 for (_, h), w in posterior.items())
    assert share == sum(sum(w for (_, h), w in posterior.items()
                            if h[i] == 3) for i in range(2)) / 2
    _, weighted, _ = triple(tuple(a + 1 for a in ages))
    tilt = weighted / evidence
    for a in ages:
        tilt *= a / (a + 1)
    assert 0 < tilt < 1
    for name, value in (
        ("Evidence", evidence), ("Species cherry AB", species[3]),
        ("Joint mode AB, AB, AB", posterior[mode]), ("Prior agreement", same),
        ("Posterior agreement", agreement), ("Posterior AB gene fraction", share),
        ("Posterior mean exp(-root age)", tilt),
    ):
        print(f"{name}: {float(value):.10f}")


if __name__ == "__main__":
    main()
