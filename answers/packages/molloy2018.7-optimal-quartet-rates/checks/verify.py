from fractions import Fraction as F
from functools import cache
from itertools import combinations, product
from math import exp, expm1, isclose, log1p, prod, sqrt


@cache
def ancestral_attenuation(parities, rate):
    """Integrate the full Kingman race, including odd-even and even-even events."""
    if len(parities) <= 1:
        return F(1)
    pairs = tuple(combinations(range(len(parities)), 2))
    total = F(0)
    for i, j in pairs:
        merged = [p for k, p in enumerate(parities) if k not in (i, j)]
        merged.append(parities[i] ^ parities[j])
        total += ancestral_attenuation(tuple(sorted(merged)), rate)
    return total / (len(pairs) + F(rate, 2) * sum(parities))


def moment_by_race(pairing, marked, tau_discount, interval_discount, rate):
    """Compute a sign moment for a marked leaf set without the closed fourth moment."""
    entry = []
    for x, y in pairing:
        bits = (int(x in marked), int(y in marked))
        exponent = 1 + (rate // 2) * sum(bits)
        no_merge = interval_discount ** exponent
        after_merge = interval_discount ** ((rate // 2) * (bits[0] ^ bits[1]))
        decay_change = exponent - (rate // 2) * (bits[0] ^ bits[1])
        entry.append(((bits, no_merge),
                      ((bits[0] ^ bits[1],), (after_merge - no_merge) / decay_change)))
    above = sum(w1 * w2 * ancestral_attenuation(tuple(sorted(a + b)), rate)
                for (a, w1), (b, w2) in product(*entry))
    return tau_discount ** ((rate // 2) * len(marked)) * above


def check_pattern_laws():
    pairings = (((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2)))
    bit_vectors = tuple(product((-1, 1), repeat=4))
    checks = 0
    for rate, tau, f in product((2, 4, 6), (F(1, 2), F(3, 4)), (F(1), F(3, 4), F(2, 3))):
        u = tau ** rate / (1 + rate)
        v = u * f ** rate
        b = f ** (1 + rate)
        a = (1 - b) / (1 + rate)
        w = tau ** (2 * rate) * (a * a + 2 * a * b / (1 + rate)
                                 + 3 * b * b / ((3 + rate) * (1 + rate)))
        p = (1 + 2 * u - 4 * v + w) / 8
        q = (1 - 2 * u + w) / 8
        laws = []
        for true_pairing in pairings:
            subsets = tuple(combinations(range(4), 2)) + ((0, 1, 2, 3),)
            moments = {marked: moment_by_race(true_pairing, marked, tau, f, rate)
                       for marked in subsets}
            assert moments[(0, 1, 2, 3)] == w
            assert all(moments[ix] == (u if ix in true_pairing else v) for ix in subsets[:-1])
            law = {s: (1 + sum(prod(s[i] for i in ix) * val
                               for ix, val in moments.items())) / 16 for s in bit_vectors}
            assert sum(law.values()) == 1 and min(law.values()) > 0
            for observable in pairings:
                split_probability = sum(law[s] for s in bit_vectors
                                        if s[observable[0][0]] == s[observable[0][1]]
                                        and s[observable[1][0]] == s[observable[1][1]]
                                        and s[observable[0][0]] != s[observable[1][0]])
                assert split_probability == (p if observable == true_pairing else q)
            laws.append(law)
            checks += len(law)
        for pattern in bit_vectors:
            if sum(pattern) != 0:
                assert len({law[pattern] for law in laws}) == 1
    print(f"Full merger-race calculation agrees with the displayed law on {checks} patterns.")


def exponent(rate, tau, f):
    u = exp(-rate * tau) / (1 + rate)
    b = exp(-(1 + rate) * f)
    a = -expm1(-(1 + rate) * f) / (1 + rate)
    w = exp(-2 * rate * tau) * (a * a + 2 * a * b / (1 + rate)
                               + 3 * b * b / ((3 + rate) * (1 + rate)))
    q = (1 - 2 * u + w) / 8
    difference = u * (-expm1(-rate * f)) / 2
    gap = difference / (sqrt(q + difference) + sqrt(q))
    return -log1p(-gap * gap)


def denominator_derivative(rate, tau):
    ge = exp(tau * rate)
    h = ((1 + rate) * ge - 1) / rate
    dh = ((tau * rate * (1 + rate) - 1) * ge + 1) / (rate * rate)
    return 4 * h * dh - 4 * (2 * rate + 3) / (rate * rate * (rate + 3) ** 2)


def optimum(tau):
    lo, hi = 0.00001, 8.0 / tau
    for _ in range(65):
        mid = (lo + hi) / 2
        if denominator_derivative(mid, tau) > 0:
            hi = mid
        else:
            lo = mid
    return (lo + hi) / 2


def check_rate_limits():
    optima = []
    for tau in (0.1, 0.5, 1.0, 2.0, 5.0):
        center = optimum(tau)
        optima.append(center)
        for rate in (center / 4, center / 2, center, 2 * center, 4 * center):
            denominator = (2 * (((1 + rate) * exp(tau * rate) - 1) / rate) ** 2
                           + 4 / (rate * (rate + 3)))
            assert isclose(exponent(rate, tau, 1e-7) / (1e-7) ** 2,
                           1 / denominator, rel_tol=2e-6)
        for f in (0.04, 0.05, 0.1):
            slope = (sqrt(exp(-2 * f) / 12 + f / 2) - sqrt(exp(-2 * f) / 12)) ** 2
            assert isclose(exponent(1e-8, tau, f) / 1e-8, slope, rel_tol=2e-6)
        scores = [exponent(center * mult, tau, 1e-6) for mult in (0.8, 1.0, 1.2)]
        assert scores[1] > max(scores[0], scores[2])
    assert all(a > b for a, b in zip(optima, optima[1:]))
    print("Short-branch coefficients, conserved-rate slopes, and five rate optima checked.")
    print("Optima for terminal lengths 0.1, 0.5, 1, 2, 5:",
          ", ".join(f"{rate:.6f}" for rate in optima))


if __name__ == "__main__":
    check_pattern_laws()
    check_rate_limits()
