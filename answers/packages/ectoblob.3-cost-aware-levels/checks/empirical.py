"""Empirical schedules compared to a population optimum on a finite law."""

from dataclasses import replace
from fractions import Fraction as Q
from itertools import product
from random import Random

from verify import independent_risk, quartet_risk
from levels import Batch, empirical_schedule, optimal_schedule


def supports(batch):
    """Encode the equal-prior multinomial mixture by exact rational masses."""
    from itertools import accumulate
    from math import lcm
    denom = lcm(*(item.mass.denominator for item in batch.scenarios))
    ends = list(accumulate(int(s.mass * denom) for s in batch.scenarios))
    assert ends[-1] == denom
    return ends


def draw(batch, m, rng):
    from bisect import bisect_right
    ends = supports(batch)
    items = [replace(s, mass=Q(1, m)) for s in batch.scenarios]
    return replace(batch, scenarios=tuple(items[bisect_right(ends, rng.randrange(ends[-1]))]
                                            for _ in range(m)))


def edge_cases():
    early = replace(quartet_risk(3, 1, 1), alpha_band=(Q(1, 8), Q(1, 4)))
    later = replace(early, alpha_band=(Q(1, 3), Q(1, 2)))
    try:
        optimal_schedule((early, later))
    except ValueError as err:
        assert "no nonincreasing schedule" in str(err)
    else:
        raise AssertionError("infeasible schedule accepted")
    for axis in ("alpha_band", "beta_band"):
        open_batch = replace(early, **{axis: None})
        for rule in ("early", "late"):
            fit = optimal_schedule((early, open_batch, early), rule)
            assert fit.risk == sum(independent_risk(b, *s, rule)
                                   for b, s in zip((early, open_batch, early), fit.levels))
            assert fit.risk == 3 * optimal_schedule((early,), rule).risk


def minimax():
    for n in range(1, 7):
        for delta in (Q(1, 500), Q(1, 4), Q(13, 20)):
            fair = Q(1, 3)**n
            masses = [Q(1,3)+delta, Q(1,3)-delta/2, Q(1,3)-delta/2]
            from math import prod
            resolved = [prod(masses[y] for y in x) for x in product(range(3), repeat=n)]
            assert sum(resolved) == 1
            tv = sum(abs(p-fair) for p in resolved) / 2
            divergence = sum((p-fair)**2 / fair for p in resolved)
            assert 4*tv**2 <= divergence == (1+9*delta**2/2)**n - 1
            for f, m in [(1, 4), (8, 3)]:
                keep = Q(m, f+m)
                assert f*keep == m*(1-keep) == Q(f*m, f+m)


def calibration():
    rng = Random(44281)
    truth = tuple(replace(quartet_risk(n, 1, 5), weight=Q(1, 2)) for n in (6, 12))
    oracle = optimal_schedule(truth)
    print("Population", oracle.levels, float(oracle.risk))
    for m in (256, 2048):
        sample = tuple(draw(b, m, rng) for b in truth)
        result = empirical_schedule(sample, 1, Q(5), Q(1, 20))
        learned = result.fit
        risk = sum(independent_risk(b, *u, "early") for b, u in zip(truth, learned.levels))
        assert learned.risk == sum(independent_risk(b, *u, "early")
                                   for b, u in zip(sample, learned.levels))
        assert learned.risk <= sum(independent_risk(b, *u, "early")
                                    for b, u in zip(sample, oracle.levels))
        assert risk >= oracle.risk
        print(f"m={m}", learned.levels, f"fit={float(learned.risk):.7f}",
              f"risk={float(risk):.7f} excess={float(risk-oracle.risk):.7f}",
              f"radius={result.excess_bound:.7f}")


if __name__ == "__main__":
    edge_cases()
    minimax()
    calibration()
