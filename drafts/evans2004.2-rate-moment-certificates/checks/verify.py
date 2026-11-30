#!/usr/bin/env python3
"""Independent exact witness checks and high-precision analytic regressions.

This script does not compile Lean and does not turn numerical checks into proofs.
"""

from fractions import Fraction as F
import json
from pathlib import Path
import random
import mpmath as mp

from infer import exp_negative_bounds, negative_log_interval, identified_interval

mp.mp.dps = 100


def real(x):
    return mp.mpf(x.numerator) / x.denominator if isinstance(x, F) else mp.mpf(x)


def moments(weights, rates):
    return (sum(weights), sum(w * r for w, r in zip(weights, rates)),
            sum(w * r * r for w, r in zip(weights, rates)))


def correlation(weights, rates, t):
    return sum(real(w) * mp.exp(-real(t) * real(r)) for w, r in zip(weights, rates))


def run():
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
                upper = 1 - 1 / real(M) + mp.exp(-real(M * t)) / real(M)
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
            upper = 1 - 1 / real(M) + mp.exp(-real(M * t)) / real(M)
            lower = mp.exp(-real(t))
            assert lower - mp.mpf("1e-90") <= lap <= upper + mp.mpf("1e-90")
            slope = sum(real(x * y) * mp.exp(-real(t * y)) for x, y in zip(w, r))
            assert slope >= mp.exp(-real(M * t)) - mp.mpf("1e-90")
            s = t / 3
            drop = correlation(w, r, s) - lap
            assert real(t - s) <= mp.exp(real(M * t)) * drop + mp.mpf("1e-90")
            counts["analytic_law_cases"] += 1

    for x in [F(0), F(1, 10), F(1), F(7), F(100)]:
        for terms in [2, 4, 8, 12]:
            a, b = exp_negative_bounds(x, terms)
            truth = mp.exp(-real(x))
            assert real(a) <= truth + mp.mpf("1e-90") <= real(b) + mp.mpf("2e-90")
            assert a <= b
            counts["exponential_enclosures"] += 1
    for c in [F(1), F(99, 100), F(4, 5), F(1, 2), F(1, 10), F(1, 10**8)]:
        lo, hi = negative_log_interval(c, F(1, 10**12))
        truth = -mp.log(real(c))
        assert real(lo) <= truth + mp.mpf("1e-90") <= real(hi) + mp.mpf("2e-90")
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
        truth_lo = -mp.log(real(ch))
        assert real(lo[0]) <= truth_lo + mp.mpf("1e-90") <= real(lo[1]) + mp.mpf("2e-90")
        z = 1 - M * (1 - cl)
        if z <= 0:
            assert result["upper_endpoint_enclosure"] is None
        else:
            hi = tuple(F(x) for x in result["upper_endpoint_enclosure"])
            truth_hi = -mp.log(real(z)) / real(M)
            assert real(hi[0]) <= truth_hi + mp.mpf("1e-90") <= real(hi[1]) + mp.mpf("2e-90")
        counts["endpoint_cases"] += 1
    assert not identified_interval(F(-1), F(2))["feasible"]
    assert not identified_interval(F(2), F(2))["feasible"]
    counts["endpoint_cases"] += 2
    report = {"status": "passed", "counts": counts,
              "runtime_verification_record": "checks/VERIFICATION.md",
              "interpretation": "exact witness identities and high-precision regressions only"}
    Path(__file__).with_name("results.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    run()
