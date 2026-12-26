"""Check the finite likelihood and calibration formulas with rational arithmetic."""

import json
from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from itertools import product
from math import comb, factorial, prod


def profiles(total, slots, limit):
    """Yield nonincreasing count vectors of a given length and sum."""
    if not slots:
        if not total:
            yield ()
        return
    for first in range(min(limit, total), -1, -1):
        if total - first <= first * (slots - 1):
            for remainder in profiles(total - first, slots - 1, first):
                yield (first,) + remainder


@cache
def uniform_profile_law(total, slots):
    result = []
    for v in profiles(total, slots, total):
        multiplicities = Counter(v)
        numerator = factorial(slots) * factorial(total)
        denominator = slots**total * prod(factorial(i) for i in v)
        denominator *= prod(factorial(i) for i in multiplicities.values())
        result.append((v, Fraction(numerator, denominator)))
    assert sum(weight for _, weight in result) == 1
    return result


def powers(probabilities, counts):
    return prod(p**i for p, i in zip(probabilities, counts, strict=True) if i)


def group_ratio(v):
    return prod(Fraction(len(v) * i, sum(v))**i for i in v if i)


def fitted_p(n, k):
    return min(Fraction(k, n), Fraction(3, 4))


def ratio(u, v):
    n, k = sum(u) + sum(v), sum(v)
    hat = fitted_p(n, k)
    labels = u + v
    saturated = powers(tuple(Fraction(i, n) for i in labels), labels)
    fitted = powers(((1-hat)/4,) * 4 + (hat/12,) * 12, labels)
    return saturated / fitted


def factorized_ratio(u, v):
    n, k = sum(u) + sum(v), sum(v)
    empirical, hat = Fraction(k, n), fitted_p(n, k)
    mass = 1
    if k:
        mass *= (empirical / hat)**k
    if n > k:
        mass *= ((1-empirical)/(1-hat))**(n-k)
    return group_ratio(u) * group_ratio(v) * mass


def conditional_law(n, k):
    law = defaultdict(Fraction)
    count = 0
    for (u, up), (v, vp) in product(
        uniform_profile_law(n-k, 4), uniform_profile_law(k, 12)
    ):
        statistic = ratio(u, v)
        assert statistic == factorized_ratio(u, v)
        law[statistic] += up * vp
        count += 1
    return law, count


def exact_tail(law, threshold):
    return sum((mass for value, mass in law.items() if value >= threshold), Fraction(0))


def mixture(weights, p):
    n = len(weights) - 1
    return sum(comb(n, k) * p**k * (1-p)**(n-k) * weight
               for k, weight in enumerate(weights))


def split_bernstein(coefficients, t):
    left, right = [coefficients[0]], [coefficients[-1]]
    while len(coefficients) > 1:
        coefficients = [(1-t)*a + t*b for a, b in zip(coefficients, coefficients[1:])]
        left.append(coefficients[0])
        right.append(coefficients[-1])
    return left, right[::-1]


def bound_maximum(weights, rounds):
    initial, _ = split_bernstein(weights, Fraction(3, 4))
    pieces = [initial]
    for _ in range(rounds):
        pieces = [part for piece in pieces for part in split_bernstein(piece, Fraction(1, 2))]
    lower = max(max(piece[0], piece[-1]) for piece in pieces)
    upper = max(map(max, pieces))
    return lower, upper


def labelled_counts(total, slots):
    if slots == 1:
        yield (total,)
        return
    for first in range(total + 1):
        for remainder in labelled_counts(total-first, slots-1):
            yield (first,) + remainder


def verify_level_violation():
    n = 6
    exact_laws = [conditional_law(n, k)[0] for k in range(n+1)]
    fitted = [fitted_p(n, k) for k in range(n+1)]
    fitted_tails = {
        (k, observed): mixture([exact_tail(law, observed) for law in exact_laws], fitted[k])
        for k, group in enumerate(exact_laws) for observed in group
    }
    direct_laws = [defaultdict(Fraction) for _ in range(n+1)]
    for counts in labelled_counts(n, 16):
        u, v = counts[:4], counts[4:]
        k = sum(v)
        ways = comb(n, k) * prod(factorial(sum(group)) for group in (u, v))
        ways //= prod(factorial(i) for i in counts)
        weight = Fraction(ways, comb(n, k) * 4**(n-k) * 12**k)
        direct_laws[k][ratio(u, v)] += weight
    assert direct_laws == exact_laws
    conditional = [
        sum(mass for observed, mass in law.items() if fitted_tails[k, observed] <= Fraction(1,20))
        for k, law in enumerate(direct_laws)
    ]
    assert conditional == [
        Fraction(19,1024), Fraction(1,16), Fraction(1,32), Fraction(43,2304),
        Fraction(71,2304), Fraction(211,3456), Fraction(1669,13824)
    ]
    size = mixture(conditional, Fraction(18,25))
    assert size == Fraction(514305787,10**10) > Fraction(1,20)
    return str(size)


def verify():
    counts = {"group_profile_pairs": 0, "conditional_tail_levels": 0,
              "fixed_parameter_tails": 0}
    example = None
    for n in range(1, 13):
        laws = []
        for k in range(n+1):
            law, profiles_checked = conditional_law(n, k)
            counts["group_profile_pairs"] += profiles_checked
            assert sum(law.values()) == 1
            for value in law:
                tail = exact_tail(law, value)
                assert sum(mass for v, mass in law.items() if exact_tail(law, v) <= tail) == tail
                counts["conditional_tail_levels"] += 1
            laws.append(law)
        thresholds = sorted({value for law in laws for value in law})
        for p in (Fraction(0), Fraction(1, 8), Fraction(1, 3), Fraction(3, 4)):
            fitted_law = defaultdict(Fraction)
            for k, law in enumerate(laws):
                mass = comb(n, k) * p**k * (1-p)**(n-k)
                for value, conditional_mass in law.items():
                    fitted_law[value] += mass * conditional_mass
            assert sum(fitted_law.values()) == 1
            for value in thresholds:
                weights = [exact_tail(law, value) for law in laws]
                assert mixture(weights, p) == exact_tail(fitted_law, value)
                counts["fixed_parameter_tails"] += 1
                if n == 6 and value == ratio((2, 2, 1, 0), (1,) + (0,)*11):
                    example = weights
    assert example is not None
    low, high = bound_maximum(example, 8)
    assert high >= low >= mixture(example, Fraction(1, 6))
    assert high - low < Fraction(1, 10_000)
    counts["six_site_example"] = {
        "fitted_tail_at_p_one_sixth": str(mixture(example, Fraction(1, 6))),
        "composite_lower_bound_rounded_down": low.numerator * 1_000_000 // low.denominator,
        "composite_upper_bound_rounded_up": -(-high.numerator * 1_000_000 // high.denominator),
        "bound_scale": 1_000_000,
    }
    counts["six_site_fitted_test_size_at_p_eighteen_twenty_fifths"] = verify_level_violation()
    return counts


if __name__ == "__main__":
    print(json.dumps(verify(), indent=2))
