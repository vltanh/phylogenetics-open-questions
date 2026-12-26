"""Rational verification for the proposal, factor gate and audit."""
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import prod
from random import Random

from search import audit_menu, audit_budget, jitter_density, menu_risk, mh_probability, prefix_mh, quartet_weights


def verify_jitter():
    d = {(0,1):F(1), (0,2):F(4), (0,3):F(5), (1,2):F(5), (1,3):F(4), (2,3):F(1)}
    weight = quartet_weights(d, F(1, 4))
    assert sum(weight) == 1 and weight[0] > weight[1] > weight[2] > 0
    radius = F(2)
    lengths = (F(1, 4), F(3, 4), F(5, 2))
    for ray, x in product(range(3), lengths):
        knots = sorted({F(0), max(0, x-radius), max(0, radius-x), x+radius})
        mass = sum(
            (b-a)*jitter_density(ray, x, other, (a+b)/2, radius, weight)
            for a,b in zip(knots, knots[1:]) for other in range(3)
        )
        assert mass == 1

    def history_probability(ray, length, bit):
        first = 1/(2+ray+length)
        return first if bit == 0 else 1-first

    def score(ray, length, bit):
        return (1+length)/((ray+2)*(bit+2))

    count = 0
    states = tuple(product(range(3), lengths, (0, 1)))
    for x, y in product(states, repeat=2):
        fwd = jitter_density(*x[:2], *y[:2], radius, weight) * history_probability(*y)
        rev = jitter_density(*y[:2], *x[:2], radius, weight) * history_probability(*x)
        assert (fwd == 0) == (rev == 0)
        if not fwd:
            continue
        for beta in (1, 2, 5):
            a = score(*x)**beta * fwd * mh_probability(score(*x), score(*y), fwd, rev, beta)
            b = score(*y)**beta * rev * mh_probability(score(*y), score(*x), rev, fwd, beta)
            assert a == b
            count += 1
    # Equal targets and unequal proposals violate detailed balance if the
    # Hastings correction is wrongly squared as well as the target ratio.
    assert F(1, 2) * (F(1, 4)/F(1, 2))**2 != F(1, 4)
    return count


def verify_prefix():
    rng = Random(51722)
    count = saved = baseline = 0
    for _ in range(1800):
        old = F(rng.randint(1, 20), rng.randint(1, 30))
        prior = F(rng.randint(1, 30), rng.randint(1, 30))
        cached = tuple(F(rng.randint(1, 3), 3) for _ in range(rng.randint(0, 4)))
        values = tuple(F(rng.randint(1, 12), 12) for _ in range(rng.randint(1, 14)))
        q, r = F(rng.randint(1, 8), 8), F(rng.randint(1, 8), 8)
        beta, draw = rng.randint(1, 5), F(rng.randint(1, 999), 1000)
        expected = draw <= mh_probability(old, prior*prod(cached)*prod(values), q, r, beta)
        decision, cost = prefix_mh(old, prior, cached, tuple(lambda x=x: x for x in values), q, r, beta, draw)
        assert decision == expected
        count += 1
        saved += len(values)-cost
        baseline += len(values)
    assert saved > 0
    return count, saved, baseline


def exact_miss(size, witness, picks, epsilon):
    """Worst guide always requests the smallest-index unused nonwitness."""
    @cache
    def check(remaining, left):
        if left == 0:
            return F(1)
        if len(remaining) == 1:
            return F(0)
        guide = min(remaining-{witness})
        return sum(
            (epsilon/len(remaining) + (1-epsilon if i == guide else 0)) * check(remaining-{i}, left-1)
            for i in remaining if i != witness
        )

    return check(frozenset(range(size)), picks)


def verify_audit():
    trials = 0
    for size in range(2, 9):
        for picks in range(size+1):
            for epsilon in (F(0), F(1, 4), F(4, 5), F(1)):
                assert menu_risk(size, 1, picks, epsilon) == exact_miss(size, size-1, picks, epsilon)
                trials += 1
    risk, epsilon = F(1, 20), F(1, 2)
    count = audit_budget(100, 10, risk, epsilon)
    assert menu_risk(100, 10, count, epsilon) <= risk < menu_risk(100, 10, count-1, epsilon)

    reports = []
    target = 8
    vals = tuple(map(F, (1, 2, 4, 2, 1, 4, 1, 3, 8)))
    for epsilon in (F(0), F(1)):
        report = audit_menu(list(range(len(vals))), F(7),
                            lambda i: vals[i]+3, lambda i: vals[i], lambda i: i,
                            epsilon, F(0), Random(51722))
        assert report.winner == target and report.excluded == 8 and report.evaluated == 1
        reports.append(report)
    assert len(reports) == 2
    return trials, count


if __name__ == '__main__':
    reversible = verify_jitter()
    count, saved, baseline = verify_prefix()
    audits, budget = verify_audit()
    print(f"Verified {reversible} detailed-balance comparisons and {count} exact prefix decisions.")
    print(f"Skipped {saved} of {baseline} simulated factor calls, and verified {audits} sharp audit probabilities.")
    print(f"Example audit budget is {budget} distinct evaluations for a 100-move menu with ten witnesses.")
