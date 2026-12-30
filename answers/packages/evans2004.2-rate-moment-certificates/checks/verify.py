#!/usr/bin/env python3
"""Test the rate witnesses and the tripod likelihood by direct evaluation."""

from fractions import Fraction as F
import json
from pathlib import Path
import random
from decimal import Decimal, getcontext
from itertools import product
from math import prod

from infer import exp_negative_bounds, negative_log_interval, identified_interval

getcontext().prec = 100


def real(x):
    return Decimal(x.numerator) / x.denominator if isinstance(x, F) else Decimal(x)


def moments(weights, rates):
    return (sum(weights), sum(w * r for w, r in zip(weights, rates)),
            sum(w * r * r for w, r in zip(weights, rates)))


def correlation(weights, rates, t):
    return sum(real(w) * Decimal.exp(-real(t) * real(r)) for w, r in zip(weights, rates))


def patterns(weights, rates, u):
    """Sum over the hidden bit, using no transform inversion."""
    signs = [-1, 1]
    def conditional(r):
        def edge(t, a, b):
            return (1 + a*b * (-t*r).exp()) / 2
        return [sum(edge(u - 2, 1, i) * edge(2, i, x) * edge(2, i, y) * edge(u, 1, z)
                    for i in signs) for x, y, z in product(signs, repeat=3)]
    return [sum(w * p for w, p in zip(weights, column))
            for column in zip(*(conditional(r) for r in rates))]


def tripod_test():
    """Compare the tables at different edge lengths on a common grid."""
    gap = Decimal("1e-25")
    for s in [Decimal("3"), Decimal("6")]:
        t = s + gap
        old = [Decimal(4), s, 2*s, s+4]
        new = [Decimal(4), t, 2*t, t+4]
        d = 2
        n = d + 1 + len(new)
        bits = list(product([0, 1], repeat=n))
        steps = [Decimal("1.5")/n, Decimal("0.5")/n]
        rates = [sum(steps[b] for b in row) for row in bits]
        weights = [Decimal(1)/len(bits)] * len(bits)
        changed = weights[:]
        for j in range(len(new)):
            roots = [Decimal(0)] * (d + 1) + new
            roots[d + 1 + j] = Decimal(0)
            coeff = [[-(-v * steps[1]).exp(), (-v * steps[0]).exp()] for v in roots]
            signed = [prod(c[b] for c, b in zip(coeff, row)) for row in bits]
            for k in range(d+1):
                assert abs(sum(w * x**k for w, x in zip(signed, rates))) < Decimal("1e-85")
            for k, v in enumerate(new):
                if j != k:
                    assert abs(correlation(signed, rates, v)) < Decimal("1e-85")
            response = correlation(signed, rates, new[j])
            scale = (correlation(weights, rates, old[j]) -
                     correlation(weights, rates, new[j])) / response
            changed = [w + scale*z for w, z in zip(changed, signed)]
        assert min(changed) > 0 and changed != weights
        assert all(abs(a-b) < Decimal("1e-85")
                   for a, b in zip(moments(weights, rates), moments(changed, rates)))
        assert abs(correlation(weights, rates, 5) -
                   correlation(changed, rates, 5)) > Decimal("1e-55")
        p, q = patterns(weights, rates, s), patterns(changed, rates, t)
        assert min(p) > 0 and abs(sum(p) - 1) < Decimal("1e-85")
        assert all(abs(a-b) < Decimal("1e-85") for a, b in zip(p, q))


def law_statistic_tests():
    """Exercise the equivalences at the collision and away from it."""
    tol = Decimal("1e-82")
    half = Decimal("0.5")

    def law(weights, rates):
        atoms = {}
        for w, r in zip(weights, rates, strict=True):
            assert w > 0 and r > 0
            atoms[r] = atoms.get(r, Decimal(0)) + w
        assert abs(sum(atoms.values()) - 1) < tol
        return list(atoms.values()), list(atoms.keys())

    def mix(mu, nu, a):
        assert 0 < a < 1
        return law([(1-a)*w for w in mu[0]] + [a*w for w in nu[0]], mu[1] + nu[1])

    def lap(mu, t):
        return correlation(*mu, t)

    def table_gap(mu, nu, u):
        return max(abs(a-b) for a, b in zip(patterns(*mu, u), patterns(*nu, u), strict=True))

    def same_moments(mu, nu):
        mass, mean, second = moments(*mu)
        assert abs(mass-1) < tol and abs(mean-1) < tol and second < Decimal("1.1")
        assert all(abs(a-b) < tol for a, b in zip(moments(*mu), moments(*nu), strict=True))

    def probes(nodes, x):
        roots = [Decimal(0)] * 3 + [Decimal(v) for v in nodes]
        n = len(roots)
        steps = [Decimal("1.5")/n, Decimal("0.5")/n]
        bits = list(product([0, 1], repeat=n))
        rates = [sum(steps[b] for b in row) for row in bits]
        mask = [[-(-v * steps[1]).exp(), (-v * steps[0]).exp()] for v in roots]
        q = [prod(pair[b] for pair, b in zip(mask, row, strict=True)) for row in bits]
        assert all(abs(v) < tol for v in moments(q, rates))
        assert all(abs(correlation(q, rates, v)) < tol for v in nodes)
        pair = [law([(1+s*w/2)/len(q) for w in q], rates) for s in [-1, 1]]
        rho, eta = sorted(pair, key=lambda mu: lap(mu, x))
        same_moments(rho, eta)
        assert lap(eta, x) - lap(rho, x) > Decimal("1e-45")
        return rho, eta

    rho, eta = probes([4, 6, 12, 10], 8)
    mu, nu = probes([4], 8)
    assert table_gap(rho, eta, 6) < tol
    assert table_gap(rho, eta, 4) > Decimal("1e-45")
    s, e = half, half/2
    t = s + e*(lap(eta, 8)-lap(rho, 8))/(4*(1-e)*(lap(nu, 8)-lap(mu, 8)))
    assert s < t < 1
    tau = mix(rho, eta, half)
    left = mix(mix(mu, nu, s), tau, e)
    middle = mix(mix(mu, nu, s), mix(rho, eta, Decimal("0.75")), e)
    right = mix(mix(mu, nu, t), tau, e)
    same_moments(left, middle)
    same_moments(middle, right)
    assert table_gap(left, middle, 6) < tol
    assert table_gap(middle, right, 4) < tol
    assert table_gap(left, right, 4) > Decimal("1e-45")
    assert table_gap(left, right, 6) > Decimal("1e-45")

    def pair(z, w):
        assert z*z < w < z
        x = (z-w)/(2*(1-z))
        y = (w-x*z)/(z-x)
        a = (z-x)/(y-x)
        p = law([1-a, a], [-x.ln()/4, -y.ln()/4])
        assert abs(lap(p, 4)-z) < tol and abs(lap(p, 8)-w) < tol
        return p

    z, e = Decimal("0.4"), Decimal(1)/16
    for w in [Decimal("0.21"), Decimal("0.31")]:
        p = pair(z, w)
        residual = pair((z-e*lap(tau, 4))/(1-e), (w-e*lap(tau, 8))/(1-e))
        assert table_gap(p, mix(residual, tau, e), 4) < tol

    def atom(r):
        return law([Decimal(1)], [Decimal(r)])

    a = 1/(1+Decimal(-4).exp())
    p, q = atom(2), mix(atom(1), atom(3), a)
    assert abs(lap(p, 4)-lap(q, 4)) < tol
    for u in [3, 4, 6]:
        assert abs(lap(p, 2*u)-lap(p, u)**2) < tol
        assert lap(q, 2*u) > lap(q, u)**2
        assert table_gap(p, q, u) > Decimal("1e-20")

    for u, x, c in [(4, Decimal(6), Decimal("0.003")),
                    (6, Decimal(8), Decimal("0.0005"))]:
        rho, eta = probes(sorted({4, u, 2*u, u+4}), x)
        a = (lap(eta, x)-c)/(lap(eta, x)-lap(atom(1), x))
        mu, nu = mix(rho, atom(1), a), mix(eta, atom(1), a)
        same_moments(mu, nu)
        assert table_gap(mu, nu, u) < tol
        assert abs(lap(nu, x)-c) < tol and lap(mu, x) < c
        lo, hi = Decimal(0), x
        for _ in range(320):
            s = (lo+hi)/2
            if lap(mu, s) < c:
                hi = s
            else:
                lo = s
        assert 0 < s < x and abs(lap(mu, s)-c) < tol
        y = (s+x)/2
        a = (c-lap(mu, y))/(lap(nu, y)-lap(mu, y))
        witness = mix(mu, nu, a)
        same_moments(mu, witness)
        assert abs(lap(witness, y)-c) < tol and table_gap(mu, witness, u) < tol


def run():
    tripod_test()
    law_statistic_tests()
    counts = {"exact_extremal_laws": 0, "analytic_law_cases": 0,
              "positive_endpoint_limits": 0, "certified_log_enclosures": 0,
              "exponential_enclosures": 0, "endpoint_cases": 0}
    for M in [F(1), F(3, 2), F(2), F(7, 2), F(10)]:
        w, r = [1 - 1 / M, 1 / M], [F(0), M]
        assert moments(w, r) == (1, 1, M)
        counts["exact_extremal_laws"] += 1
        for theta in [F(0), F(1, 7), F(1, 2), F(1)]:
            v = [theta * (1 - 1 / M), 1 - theta, theta / M]
            m = moments(v, [F(0), F(1), M])
            assert m == (1, 1, 1 + theta * (M - 1))
            counts["exact_extremal_laws"] += 1
        if M > 1:
            for a in [F(1, 2), F(1, 10), F(1, 100), F(1, 10000)]:
                b = (M - a) / (1 - a)
                q = (1 - a) / (b - a)
                assert a > 0 and b > 1 and 0 < q < 1
                assert moments([1 - q, q], [a, b]) == (1, 1, M)
                counts["exact_extremal_laws"] += 1
            for t in [F(1, 10), F(1), F(3)]:
                upper = 1 - 1 / real(M) + Decimal.exp(-real(M * t)) / real(M)
                gaps = []
                for a in [F(1, 10), F(1, 100), F(1, 10000)]:
                    b = (M - a) / (1 - a)
                    q = (1 - a) / (b - a)
                    lap = correlation([1 - q, q], [a, b], t)
                    assert lap < upper
                    gaps.append(upper - lap)
                assert gaps[0] > gaps[1] > gaps[2] > 0
                counts["positive_endpoint_limits"] += 1

    rng = random.Random(2004)
    for _ in range(64):
        n = rng.randrange(2, 12)
        raw_w = [rng.randrange(1, 20) for _ in range(n)]
        w = [F(v, sum(raw_w)) for v in raw_w]
        raw_r = [F(rng.randrange(0, 50), 7) for _ in range(n)]
        mean = sum(x * y for x, y in zip(w, raw_r))
        r = [x / mean for x in raw_r]
        _, m1, M = moments(w, r)
        assert m1 == 1 and M >= 1
        for t in [F(1, 8), F(3, 4), F(2)]:
            lap = correlation(w, r, t)
            upper = 1 - 1 / real(M) + Decimal.exp(-real(M * t)) / real(M)
            lower = Decimal.exp(-real(t))
            assert lower - Decimal("1e-90") <= lap <= upper + Decimal("1e-90")
            slope = sum(real(x * y) * Decimal.exp(-real(t * y)) for x, y in zip(w, r))
            assert slope >= Decimal.exp(-real(M * t)) - Decimal("1e-90")
            s = t / 3
            drop = correlation(w, r, s) - lap
            assert real(t - s) <= Decimal.exp(real(M * t)) * drop + Decimal("1e-90")
            counts["analytic_law_cases"] += 1

    for x in [F(0), F(1, 10), F(1), F(7), F(100)]:
        for terms in [2, 4, 8, 12]:
            a, b = exp_negative_bounds(x, terms)
            truth = Decimal.exp(-real(x))
            assert real(a) <= truth + Decimal("1e-90") <= real(b) + Decimal("2e-90")
            assert a <= b
            counts["exponential_enclosures"] += 1
    for c in [F(1), F(99, 100), F(4, 5), F(1, 2), F(1, 10), F(1, 10**8),
              F(1, 2**1024), F(3, 2**1024), F(1, 10**1000)]:
        lo, hi = negative_log_interval(c, F(1, 10**12))
        truth = -Decimal.ln(real(c))
        assert real(lo) <= truth + Decimal("1e-90") <= real(hi) + Decimal("2e-90")
        assert hi - lo <= F(1, 10**12)
        counts["certified_log_enclosures"] += 1

    cases = [(F(4, 5), F(2), F(0)), (F(4, 5), F(2), F(1, 100)),
             (F(1, 2), F(2), F(0)), (F(2, 5), F(2), F(0)),
             (F(4, 5), F(1), F(0)), (F(1), F(2), F(0)),
             (F(101, 100), F(2), F(1, 50))]
    for c, M, error in cases:
        result = identified_interval(c, M, error, strictly_positive=True)
        assert result["feasible"]
        cl, ch = [F(x) for x in result["correlation_interval"]]
        lo = tuple(F(x) for x in result["lower_endpoint_enclosure"])
        truth_lo = -Decimal.ln(real(ch))
        assert real(lo[0]) <= truth_lo + Decimal("1e-90") <= real(lo[1]) + Decimal("2e-90")
        z = 1 - M * (1 - cl)
        if z <= 0:
            assert result["upper_endpoint_enclosure"] is None
        else:
            hi = tuple(F(x) for x in result["upper_endpoint_enclosure"])
            truth_hi = -Decimal.ln(real(z)) / real(M)
            assert real(hi[0]) <= truth_hi + Decimal("1e-90") <= real(hi[1]) + Decimal("2e-90")
        assert result["upper_endpoint_included"] == (None if z <= 0 else M == 1 or cl == 1)
        counts["endpoint_cases"] += 1
    # A near-threshold correlation can give an extreme upper endpoint
    # even with an ordinary lower endpoint.
    z = F(1, 10**800)
    result = identified_interval((1 + z) / 2, F(2), strictly_positive=True)
    assert result["feasible"] and result["upper_endpoint_included"] is False
    a, b = map(F, result["upper_endpoint_enclosure"])
    assert real(a) <= -real(z).ln() / 2 <= real(b) and b - a <= F(1, 10**12)
    counts["endpoint_cases"] += 1
    assert not identified_interval(F(-1), F(2))["feasible"]
    assert not identified_interval(F(2), F(2))["feasible"]
    counts["endpoint_cases"] += 2
    report = {"status": "passed", "counts": counts,
              "runtime_verification_record": "checks/VERIFICATION.md",
              "interpretation": "exact witness identities and high-precision regressions only"}
    report["tripod_likelihood"] = "passed"
    report["law_statistics_and_inverse_levels"] = "passed"
    assert report == json.loads(Path(__file__).with_name("results.json").read_text())
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    run()
